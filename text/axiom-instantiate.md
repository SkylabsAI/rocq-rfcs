- Title: Instantiating Axioms

- Drivers: Gregory Malecha, ?

# Summary

Coq provides several mechanisms for declaring assumptions at the top-level, but
no means to close these assumptions after the fact. This provides a
simple compilation model, but limits the modularity available to Coq users. This
proposal aims to address this limitation by providing a syntax to instantiate
assumptions of proofs. Rather than viewing assumptions as terminals, it treats
them as holes that can be instantiated later on. This is akin to `extern`
definitions in C.

The ideas here are derived from a discussion on CEP62 and @gares's proposal
here: [coq-defunctor](https://github.com/gares/coq-defunctor)

# Proposed Semantics

Coq provides the following mechanisms to declare axioms:

- `Parameter` (also `Axiom`) declares an opaque term with no computational
  content.
- `Declare Module m : M` declares a module `m` that satisfies the module type
  `M` with no additional computational content.

The proposal introduces several commands that it "namespaces" under the generic
command prefix `Instantiate` that allow the user to fill these holes in the
proof. This avoids funtorization (which is infectous) and provides something
similar to C-style (recursive) linking.

## Semantics (Logical & Extra-logical)

Before presenting the more mundane notion of concrete syntax, we consider the
semantics in the abstract. Consider an operation, `instantiate(axiom, value)`
that says that `value` is the (a?) definition for the axiom (or module) named
`axiom`.

There are several options for how this command could impact the system:

1. It could introduce a *syntactic* equality between `axiom` and `value`. After
   the command runs, `axiom` would be similar to a `Notation` for its
   instantiation.
2. It could introduce a *definitional* equality between `axiom` and `value`.
   That is, the command changes `Parameter axiom` to `Definition axiom := value`.
3. It could introduce a *provable* equality axiom, i.e. `Axiom axiom_is_value :
   axiom = value`. There is some infinite regress here, but this axiom would
   probably *not* be instantiatable.
4. It could have *no logical effect*, but only an extra-logical effect. For
   example, for the purpose of commands such as `Print Assumptions` and
   `Extraction`.

NOTE This proposal is both an imperative and *highly global* change to the
system and it is important that it inter-operates with the Coq system correctly
on all levels, i.e.

1. They can not be used to compromise logical soundness
2. They need to behave well with tactics which requires being precise about the
   *syntactic* (as opposed to mearly semantic) equalities that are introduced in
   the system and where.
3. In addition, annotations such as implicit arguments, scopes, etc need to be
   considered because unifying two definitions might (depending on particular
   choices) require merging or replacing some of this information in somewhat
   ad-hoc ways.

## New Commands

This proposal comes with two commands that are very related, but largely
orthogonal. An ultimate design should consider both, but they do not need to be
implemented at the same time (or both be implemented at all).

### Instantiating an Axiom

A new command, `Instantiate Parameter`, can be used to instantiate a top-level
axiom declared with `Parameter` (or `Axiom`).

```coq
Axiom foo : nat.

(* [foo] is treated as an axiom *)

Definition foo_impl : nat := 3.
Instantiate Parameter foo := foo_impl.
(* imperatively runs [instantiate(foo, foo_impl)], see above
   discussion on the possibilities for what this could mean. *)
```

### Instantiating a Module

A new command, `Instantiate Module`, can be used to instantiate a module
declared with `Declare Module`.

```coq
Module Type A_NUM.
  Parameter foo : nat.
  Axiom foo_non_zero : foo <> 0.
End A_NUM.

Declare Module a_num : A_NUM.

(* [a_num.foo] has no computational content *)

Module use_1 <: A_NUM.
  Definition foo : nat := 1.
  Theorem foo_non_zero : foo <> 0.
  Proof. lia. Qed.
End use_1.

Instantiate Module a_num := use_1.

(* imperatively runs [instantiate(a_num, use_1)], see the above
   discussion on the possibilities for what this could mean. *)
```

Because modules wrap up multiple components (and module types potentially hide
components), we are forced to answer an additional question which can be seen
with the following example:

```coq
Module Type FOO.
  Parameter foo : nat.
End FOO.
Declare Module foo : FOO.

Module foo_impl <: FOO.
  Definition bar : nat := 3.
  Definition foo : nat := bar.
  Theorem foo_non_zero : foo <> 0.
  Proof. compute. lia. Qed.
End foo_impl.

Instantiate Module foo := foo_impl.

Fail Check foo.foo_non_zero.
```

Since `foo` is declared with an opaque ascription (the only kind of ascription
permitted by `Declare Module`), components of `foo_impl` that are not exposed by
the `FOO` module type are not available through `foo`. This causes the `Check
foo.foo_non_zero` to fail, similarly to `Check foo.bar`. Note, this is even
desireable if we opt for a syntactic equality.


If we opt for a definitional equality (or stronger), note that computation can
still expose these implementation details, e.g.

```coq
Eval cbv beta iota zeta delta - [ foo_impl.bar ] in foo.foo.
(* = foo_impl.bar *)
```

However, if this line were run before the `Instantiate Module` line, the term
`foo.foo` would be a neutral form (as is the case in Coq now).

## Requirements

Since `Instantiate Parameter` and `Instantiate Module` introduce global side
effects into the system, they come with several important requirements to ensure
logical soundness.

### Acyclicity

It is necessary to check the acyclicity of definitions when instantiating an axiom.
Consider the following:

```coq
Parameter infinity : nat.

Fail Instantiate Parameter infinity := infinity + 1.
```

This instantiation requires constructing an infite natural number which is not
sound. The requirement of acyclicity much be checked in a deep way, i.e.

```coq
Parameter a_num : nat.

Definition foo (n : nat) : nat := n + a_num.

Fail Instantiate Parameter a_num := foo 1.
```

The same acyclicity (through visible and invisible definitions) is necessary to
check for `Instantiate Module`.

### Instantiation with Unnamed Terms

The current version of this CEP leaves open the question of whether axioms (and
modules) should be instantiatable with expressions (functor applications) rather
than simply names.

This seems *at least* difficult to support in the module case because functor
applications could have extra names that are hidden from the implementation and
therefore would not have any name. Providing syntactic sugar for generating an
module name could be possible, but is not viewed as a high priority.

### Multiple Instantiate Parameter

Parameters are meant to be instantiate-once definitions, i.e. once a parameter
has been instantiated, it can not be instantiated again.

```coq
Parameter foo : nat.

Instantiate Parameter foo := 3.
Fail Instantiate Parameter foo := 4.
```

#### Possible Alternatives

There are several possible relaxations of this requirements that
preserve logical soundness but some add extra-logical coherence questions.

- If compatible is defined as "syntactically equal" logical soundness is
  retained and extra-logical coherence is retained, but some might argue that
  this is still somewhat awkward. Concretely, this would allow the following:

  ```coq
  Parameter foo : nat.
  Instantiate Parameter foo := 3.
  Instantiate Parameter foo := 3. (* could succeed *)
  ```

  We do not believe that this is a crucial feature, so conservatively, this
  proposal suggests to forbid this but leave the (backwards compatible change) a
  possibility in a subsequent version.

- If compatible is taken to be "definitionally equal" (aka "convertible"),
  logical soundness is retained, but extra-logical coherence is questionable.
  Consider the following:

  ```coq
  Parameter foo : nat.
  Definition three : nat := 3.
  Definition three_sealed : nat := 3.
  Hint Opaque three_sealed.
  Instantiate Parameter foo := three.
  Instantiate Parameter foo := three_sealed. (* *could* succeed *)
  ```

  In this case, the second instantiation is justified by the logic as being a
  no-op, but the meta system (e.g. tactics) can distinguish the two terms.
  Therefore, we propose *not* supporting this.

- Unification-based instantiation

  Consider the following:
  ```coq
  Declare Module m1 : M.
  Declare Module m2 : M.
  Instantiate Module m1 := m2.
  Fail Instantiate Module m1 := m_impl.
  (* ^^ could succeed and act like [Instantiate Module m2 := m_impl]. *)
  ```

  In this case, self-instantiation might not be an error, e.g.

  ```coq
  Instantiate Module m1 := m1.
  (* acts like a no-op, [m1] is not instantiated *)
  ```

### Universes

Instantiating a term requires merging the corresponding universes. For universe
polymorphic terms, we note that the universe quantification order must match *on
the nose*, i.e. the same number of universes in the same order. Further, the
universe constraints of the implmentation must be implied by the universe
constraints of the definition (this likely requires users to write constraint
annotations explicitly).


# Extra-logial considerations

While the logic provides for a great deal of flexibility, this feature
introduces a litany of extra-logical questions to consider carefully.

## Benefits and Patterns

As noted above, see [coq-defunctor](https://github.com/gares/coq-defunctor) for
another example over multiple files.

One pattern that `Instantiate` enables is the ability to provide multiple
interfaces to the same module. Consider the following:

```coq
(* interface.v *)
Module Type T0.
  Parameter foo : nat.
End T0.
Module Type T1 <: T0. (* [T1] extends [T0] *)
  Definition foo : nat := 2.
End T1.
Module Type T2 <: T0.
  Parameter foo : nat.
  Axiom foo_even : Even foo.
End T2.

Declare Module t0 : T0.
Declare Module t1 : T1.
Declare Module t2 : T2.

(* impl.v *)
Module t.
  Definition foo := 2.
  Theorem foo_even : Even foo.
  Proof. (* ... *) Qed.
End t.

Instantiate Module t0 := t.
Instantiate Module t1 := t.
Instantiate Module t2 := t.
```

In this approach, clients can choose at what level they want to interface with
the implementation by programming against `t0`, `t1`, and `t2`. When programming
against the interface (assuming that you have not `Require`d `impl.v`) you will
get the different behaviors, e.g. with respect to opacity, of the definition
`foo` corresponding to how it is defined in the `Module Type`. Note that the
option "No Definitional Equality" described in the previous section does *not*
support this pattern of use.

## Implications for Extraction

Currently, Coq provides extraction to several programming languages including
Ocaml and Haskell; however, `Instantiate` commands can be used to construct
cyclic programs that may be difficult to represent in these languages, e.g.
especially with `Recursive Extraction Library`. Take for example the following
program:

```coq
(* x.v *)
Parameter x : nat.

Definition foo : nat := 3.

(* y.v *)
Require Import x.
Parameter y : nat.

Definition bar := foo.

(* xy.v *)
Require Import x.
Require Import y.
Instantiate Parameter x := y.
Instantiate Parameter y := bar.
```

There is no *local* way to construct 3 separate Ocaml files corresponding to the
modules here that would correspond to the above program because the dependency
graph is recursive: `y.y <- x.x` and `x.foo <- y.bar`.

# Comparison to Functors

Coq currently provides a means of achieving this sort of thing using functors.
For example,

```coq
Module using_foo (Import foo : FOO).
  (* construct a definition using [foo] *)
End using_foo.

Module foo <: FOO.
  (* implement [FOO] *)
End foo.

(* instantiate the "axiom" *)
Import Module derived := using_foo foo.
```

While workable *in theory* following this pattern pedantically is syntactically
*very* heavy weight, especially when there might be multiple levels of
dependencies in which case are forced to either: 1. deeply functorize
everything; or 2. bundle and use sharing constraints to express equalities.
Neither solution is pleasant in practice.

## Some Benefits of Functors

1. Functors are relative which enables them to be instantiated multiple times.
   On the other hand `Declare Module` (and therefore `Instantiate`) rely on
   definite references. In practice, this works well for most software stacks,
   but it is worth noting that with software the operating system generally
   serves as another level of linking, i.e. two different binaries can define
   the same symbol to be completely different things without compromising the
   integrity of the overall system. This is harder to achieve in math because
   mathematics does not have process boundaries. For example, verifying a
   property of two applications running together could require performing
   extra-logical surgery on .vo files in order to use the proofs together.
2. In addition, cognitively, the functional paradigm is simple because it avoids
   the need to answer certain difficult questions posed earlier in this
   document, e.g. does instantiation produce a syntactic equality, a semantic
   equality, or no equality at all?

## Some Benefits of Direct References & Instantiation

1. A direct semantics for mutually recursive "linking". For example, the
   acyclicity check enables factoring code in a more flexible way and stitching
   it together after-the-fact. For example, given the dependency graph `A -> B
   -> C -> D`, definite references allow writing `A` and `C` in one file with a
   `Parameter` for `B` and similarly for `B` and `D` to be implemented in
   another file with `A` and `C` as parameters. The two files can then be
   stitched together to make a single closed theory.
2. The acyclicity check relaxes some of the linear ordering requirements of Coq
   definitions. This paves the way towards *the potential* to support mutually
   recursive top-level definitions simply by "forward declaring" each definition
   and then instantiating each one in whatever order is convenient. A stumbling
   block in this approach is introduced by the imperative nature of other Coq
   commands, e.g. that introduce hints and tactics.

# Implementation Notes

An implementation *must* track a global graph of all declarations and their
dependencies. It is logical to re-use the data structure underlying the universe
graph to implement this.
