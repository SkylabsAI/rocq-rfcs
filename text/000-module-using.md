- Title: Module Using

- Drivers: Gordon Stewart (gordon@bedrocksystems.com)

----

# Summary

This CEP proposes an extension to the Coq module system to support `Use`ing
terms (constands, inductives) defined in `Module Type`s within the `Module`s
implementing those types.

It additionally proposes the `Provide` command, which eagerly checks -- at
definition time rather than at module close time -- that definitions implementing
parameters/axioms of a module type interface have the correct types.

It additionally proposes a `type_of` mechanism to avoid re-stating the types
of axioms when implementing an interface.

Each of the proposed features -- `Use`, `Provide`, and `type_of` -- is independently
useful and could be independently adopted.

Concretely:
```
Module Type INTERFACE.
  Axiom N : nat.
  Axiom S : nat.
  Axiom N_S : N = S + 1.
  Definition x := N + S.
  Definition y := S + x.
End INTERFACE.

Module Implementation : INTERFACE.
  Provide Definition N := 2.
  Provide Definition S := 1.
  Use x.
  Use y from INTERFACE. (*Specify the Module Type to disambiguate, if necessary.*)

  Lemma N_S : type_of "N_S".
  Proof. reflexivity. Qed.
End Implementation.
```

The following `Implementation'` illustrates some failure scenarios:
```
Module Implementation : INTERFACE.
  (*1. `Provide` eagerly checks that types match.*)
  Fail Provide Definition N := false.

  Provide Definition N := 2.

  (*2. You can't `Provide` a name not in the interface.*)
  Fail Provide Definition Q := 3.

  (*3a. You can't use a definition until its dependencies (here `N` and `S`) have been resolved.*)
  Fail Use x.

  Provide Definition S := 1.

  (*3b. You can't use a definition until its dependencies have been resolved (*`x` has not yet been defined).*)
  Fail Use y.

  Use x.

  (*4. You can't `Use` a definition that's not defined in `INTERFACE`.*)
  Use z.

  Use y from INTERFACE.

  Lemma N_S : type_of "N_S".
  Proof. reflexivity. Qed.
End Implementation.
```

# Motivation

The point of `Use` is to avoid code duplication.

Consider an interface to a verified C++ component (class):
```
Module Type COMPONENT.
  (*The Coq model of the component*)
  Record model : Type := { ... }.

  (*The component's representation predicate (`Qp` is a positive rational fraction)*)
  Parameter R : forall `{Σ : cpp_logic} {σ : genv} (q : Qp) (m : model), Rep.
  Declare Instance R_FracSplittable `{Σ : cpp_logic} {σ : genv} : FracSplittable_1 R.

  (*The specification of one of the component's methods (copy constructor)*)
  Definition component_copy_ctor_spec `{Σ : cpp_logic} `{component.module ⊧ σ} := [CHECK]
    SPECIFY (mangled "Component(const Component&)") $ fun this =>
      \arg{other} "other" other
      \with (q : Qp) (m : model)
      \prepost other |-> R q m
      \post this |-> R 1 m.
End COMPONENT.
```
To implement this interface in current Coq, one must (1) copy definitions (`model`
and `component_copy_ctor_spec`) or (2) factor the interface into multiple module types.

[SIDE NOTE: Including the definition `component_copy_ctor_spec` in the `Module Type` is useful;
it lets a client parameterize over the entire interface (including the parametric
definitions) with a single functor: `Module Client (Import Component : COMPONENT). ... End Client`.]

### Copy Definitions

Copy--pasting definitions works, but isn't ideal for code maintenance:
```
Module Component <: COMPONENT. (*Alternatively, opaque ascription `Component : COMPONENT`*)
  (*Copy the record*)
  Record model : Type := { ... }.

  Definition R `{Σ : cpp_logic} {σ : genv} (q : Qp) (m : model) := ...
  Lemma R_FracSplittable `{Σ : cpp_logic} {σ : genv} : FracSplittable_1 R.
  Proof. ... Qed.

  (*Copy the definition*)
  Definition component_copy_ctor_spec `{Σ : cpp_logic} `{component.module ⊧ σ} := [CHECK]
    SPECIFY (mangled "Component(const Component&)") $ fun this =>
      \arg{other} "other" other
      \with (q : Qp) (m : model)
      \prepost other |-> R q m
      \post this |-> R 1 m.
End COMPONENT.
```

### Factor Multiple Module Types

Alternatively, one can factor the interface into multiple module types:

1. Module type `PREDS` for the abstract predicates;
2. Module type `DEFINITIONS` for the definitions parameterized by the abstract predicates; and
3. Module type `OVERALL`, corresponding to `COMPONENT` above.

```
Module Type PREDS.
  Record model : Type := { ... }.
  Parameter R : forall `{Σ : cpp_logic} {σ : genv} (q : Qp) (m : model), Rep.
  Declare Instance R_FracSplittable `{Σ : cpp_logic} {σ : genv} : FracSplittable_1 R.
End PREDS.

Module Type DEFINITIONS.
  Definition component_copy_ctor_spec `{Σ : cpp_logic} `{component.module ⊧ σ} := [CHECK]
    SPECIFY (mangled "Component(const Component&)") $ fun this =>
      \arg{other} "other" other
      \with (q : Qp) (m : model)
      \prepost other |-> R q m
      \post this |-> R 1 m.
End DEFINITIONS.

Module Type OVERALL.
  Include PREDS.
  Include DEFINITIONS.
End OVERALL.

Module Overall <: OVERALL.
  Definition R `{Σ : cpp_logic} {σ : genv} (q : Qp) (m : model) := ...
  #[global] Instance R_FracSplittable `{Σ : cpp_logic} {σ : genv} : FracSplittable_1 R.
  Proof. ... Qed.

  Include DEFINITIONS.
End Overall.
```

## `Use`ing

With this proposal, the implementation could be written simply:
```
Module Component <: COMPONENT.
  Use model.

  Provide Definition R `{Σ : cpp_logic} {σ : genv} (q : Qp) (m : model) := ...
  #[global] Provide Instance R_FracSplittable : type_of "R_FracSplittable".
  Proof. ... Qed.

  Use component_copy_ctor_spec.
End COMPONENT.
```
This implementation avoids code duplication and the extra bureaucratic overhead of the
module type refactoring.

## Generative Functors

It isn't *always* possible to refactor a `Module Type` interface in the way I did above.

Consider the parameterized syntax of a language given as an inductive step relation:
```
Module Type PARAMS.
  Parameter BIT_WIDTH : nat.
End PARAMS.

Module Expr (P : PARAMS).
  Inductive expr : Prop :=
  | Val (_ : fin BIT_WIDTH)
  | Plus (_ _ : expr).
End Expr.

Module DerivedDefinitions1 (P : PARAMS).
  Module E := Expr P.
  Definition double (e : E.expr) := E.Plus e e.
End DerivedDefinitions1.

Module DerivedDefinitions2 (P : PARAMS).
  Module E := Expr P.
  Definition triple (e : E.expr) := E.Plus (E.Plus e e) e.
End DerivedDefinitions2.

Module DerivedDefinitions3 (P : PARAMS).
  Module D1 := DerivedDefinitions1 P.
  Module D2 := DerivedDefinitions2 P.
  Fail Definition pentuple (e : D1.E.expr) := D1.E.Plus (D1.double e) (D2.triple e).
  (*The command has indeed failed with message:
    In environment
    e : D1.E.expr
    The term "e" has type "D1.E.expr" while it is expected to have type "D2.E.expr".*)
End DerivedDefinitions3.
```
Because Coq functors are generative rather than applicative,
the type `D1.E.expr` differs from `D2.E.expr`, even though both types are
derived from the same `Inductive Expr ...`.

### `Use`ing

`Use` doesn't solve the problem of generative vs. applicative functors. But it does
enable the pattern to be refactored as:
```
Module Type LANG.
  Parameter BIT_WIDTH : nat.

  Inductive expr : Prop :=
  | Val (_ : fin BIT_WIDTH)
  | Plus (_ _ : expr).
End LANG.

Module Type DERIVED1.
  Parameter BIT_WIDTH : nat.
  Use expr from LANG.

  Definition double (e : expr) := Plus e e.
End DERIVED1. (*`double` is exported with "holes" for `BIT_WIDTH`, `expr` and `Plus`.*)

Module Type DERIVED2.
  Parameter BIT_WIDTH : nat.
  Use expr from LANG.

  Definition triple (e : expr) := Plus (Plus e e) e.
End DERIVED1. (*`triple` is exported with "holes" for `BIT_WIDTH`, `expr` and `Plus`.*)

Module Derived3 (Import P : PARAMS).
  Use expr from LANG.
  Use double from DERIVED1. (*Close `double` by `Derived3.expr`*)
  Use triple from DERIVED2. (*Close `triple` by `Derived3.expr`*)
  Definition pentuple (e : expr) := Plus (double e) (triple e).
End Derived3.
```
`DERIVED1` and `DERIVED2` are now module types rather than module functors. They make
sense independently so could be separated in distinct files if desired.

# Detailed design

Explain how the problem is solved by the CEP, provide a mock up, examples.

TODO: Detailed design.

TODO: Address some of Jason's examples from https://github.com/coq/coq/issues/8317.

# Drawbacks

Is the proposed change affecting any other component of the system? How?

# Alternatives

Yes, do the related works.  What do other systems do?

# Unresolved questions

* Related issue: https://github.com/coq/coq/issues/8317

* Related Coq-Club discussions:
  * https://sympa.inria.fr/sympa/arc/coq-club/2018-08/msg00035.html
  * https://sympa.inria.fr/sympa/arc/coq-club/2017-10/msg00036.html

* Other discussion:
  * https://github.com/mit-plv/bedrock2/commit/20d5fac26f#r29468057

Questions about the design that could not find an answer.
