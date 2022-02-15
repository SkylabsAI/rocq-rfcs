- Title: Incremental `Include`

- Drivers: Gordon Stewart (gordon@bedrocksystems.com) and Gregory Malecha (gregory@bedrocksystems.com)

----

# Summary

This CEP proposes an extension to the Coq module system to support incremental `Include`s of
terms (constants, inductives) defined in `Module Type`s, with concrete syntax `Use x`,
`Use x From MODULE_TYPE`, and `Use All From MODULE_TYPE`.

It additionally proposes the `Provide` command, which eagerly checks -- at
definition time rather than at module close time -- that definitions implementing
parameters/axioms of a module type interface have the correct types.

It additionally proposes a `Prove` mechanism to avoid re-stating the types
of axioms when implementing an interface.

Each of the proposed features -- `Use`, `Provide`, and `Prove` -- is independently
useful and could be independently adopted.

Concretely:
```
Module Type INTERFACE.
  Axiom N : nat.
  Definition n := N + 1.

  Axiom S : nat.
  Definition s := S + 1.

  Axiom N_S : n = S + 1.

  Definition x := N + s.
  Definition y := S + x.
End INTERFACE.

Module Implementation : INTERFACE.
  Provide Definition N := 0.
  Use n.

  Provide Definition S := 0.
  Use s.

  Prove N_S. (*Opens `Lemma N_S : n = S + 1`.*)
  Proof. reflexivity. Qed.

  Use x.
  Use y from INTERFACE. (*Specify the Module Type to disambiguate, if necessary.*)
End Implementation.
```

The following `ImplementationFail` illustrates some failure scenarios:
```
Module ImplementationFail : INTERFACE.
  (*1. `Provide` eagerly checks that types match.*)
  Fail Provide Definition N := false.

  Provide Definition N := 0.

  (*2. You can't `Provide` a name not in the interface.*)
  Fail Provide Definition Q := 3.

  (*3a. You can't use a definition until its dependencies (here `N` and `s`) have been resolved.*)
  Fail Use x.

  Provide Definition S := 0.

  Prove N_S.
  Proof. reflexivity. Qed.

  (*3b. You can't use a definition until its dependencies have been resolved (*`x` has not yet been defined).*)
  Fail Use y.

  Use x.

  (*4. You can't `Use` a definition that's not defined in `INTERFACE`.*)
  Fail Use z.

  Use y from INTERFACE.
End ImplementationFail.
```

# Motivation

The point of `Use` and `Prove` is to avoid code duplication.

Consider an interface to a verified component (in C++, this might be a verified class).
```
Module Type COMPONENT.
  (*The Coq model of the component*)
  Record model : Type := { ... }.

  (*The component's representation predicate (`Qp` is a positive rational fraction)*)
  Parameter R : forall (q : Qp) (m : model), Rep.
  (*Properties of the representation predicate*)
  Declare Instance R_Prop1 q m : Property1 (R q m).
  Declare Instance R_Prop2 q m : Property2 (R q m).
  ...
  Declare Instance R_PropN q m : PropertyN (R q m).

  (*The specifications of the component's methods*)
  Definition method_spec1 := ...
  Definition method_spec2 := ...
  ...
  Definition method_specM := ...
End COMPONENT.
```
To implement this interface in current Coq, one must (1) copy definitions (`model`,
 `method_spec1`, ..., `method_specN`) or (2) factor the interface into multiple module types.
In both cases, the types of the properties `Property1 (R q m) ... PropertyN (R q m)` must be
declared twice: in the module type and at the proof site.

### Copy Definitions

Copy--pasting definitions works, but isn't ideal for code maintenance:
```
Module Component <: COMPONENT. (*Alternatively, opaque ascription `Component : COMPONENT`*)
  (*Copy the record*)
  Record model : Type := { ... }.

  Definition R q m := ...

  (*Copy the statements of the properties*)
  Lemma R_Prop1 q m : Property1 (R q m).
  Proof. ... Qed.
  Lemma R_Prop1 q m : Property1 (R q m).
  Proof. ... Qed.
  ...
  Lemma R_PropN q m : Property1 (R q m).
  Proof. ... Qed.

  (*Copy the definitions*)
  Definition method_spec1 := ...
  Definition method_spec2 := ...
  ...
  Definition method_specM := ...
End COMPONENT.
```

### Factor Multiple Module Types

Alternatively, one can factor the interface into multiple module types:

1. Module type `PREDS` for the abstract predicates;
2. Module type `DEFINITIONS` for the definitions parameterized by the abstract predicates; and
3. Module type `OVERALL`, corresponding to `COMPONENT` above.

```
Record model : Type := { ... }.

Module Type PREDS.
  Parameter R : forall (q : Qp) (m : model), Rep.
  Declare Instance R_Prop1 q m : Property1 (R q m).
  Declare Instance R_Prop2 q m : Property2 (R q m).
  ...
  Declare Instance R_PropN q m : PropertyN (R q m).
End PREDS.

Module Type DEFINITIONS (Import P : PREDS).
  Definition method_spec1 := ...
  Definition method_spec2 := ...
  ...
  Definition method_specM := ...
End DEFINITIONS.

Module Type OVERALL.
  Include PREDS.
  Include DEFINITIONS.
End OVERALL.

Module Overall <: OVERALL.
  Definition R q m := ...
  (*Copy the statements of the properties*)
  Lemma R_Prop1 q m : Property1 (R q m).
  Proof. ... Qed.
  Lemma R_Prop1 q m : Property1 (R q m).
  Proof. ... Qed.
  ...
  Lemma R_PropN q m : Property1 (R q m).
  Proof. ... Qed.

  Include DEFINITIONS.
End Overall.
```
The extra bureaucratic overhead of the three separate module types is less than ideal.

## `Use`ing

With this proposal, the implementation could be written simply:
```
Module Component <: COMPONENT.
  Use model.

  Provide Definition R q m := ...

  #[global] Prove Instance R_Prop1. (*Opens `#[global] Instance R_Prop1 q m : Property1 (R q m).`*)
  #[global] Prove Instance R_Prop2. (*Opens `#[global] Instance R_Prop2 q m : Property2 (R q m).`*)
  ...
  #[global] Prove Instance R_PropN. (*Opens `#[global] Instance R_PropN q m : PropertyN (R q m).`*)
  Proof. ... Qed.

  Use All From COMPONENT. (*Include all definitions (terms with bodies) from `COMPONENT` in the order declared in `COMPONENT`.*)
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

Module Derived3 (Import L : LANG).
  Use expr from LANG.
  Use double from DERIVED1. (*Close `double` by `Derived3.expr`*)
  Use triple from DERIVED2. (*Close `triple` by `Derived3.expr`*)
  Definition pentuple (e : expr) := Plus (double e) (triple e).
End Derived3.
```
`DERIVED1` and `DERIVED2` are now module types rather than module functors. They make
sense independently so could be separated in distinct files if desired.

# Detailed design

We propose three new vernacular commands:

1. `Use` (id)+

In the context of a module implementation `ModuleName : ModuleTypeName`, include in lexical order the
definitions of `(id)+` from `ModuleTypeName`. The definitions may be open wrt. parameters
that appeared lexically before `id` in `ModuleTypeName`; substitute for these holes
the definitions/parameters with those names from the module currently being defined (`ModuleName`).
Fail if definitions are missing.

In the case of multiple module type ascriptions:
```
Module M <: M1 <: M2.
  Fail Use x.
End M.
```
there may be multiple syntactically distinct definitions of `x` in scope. In this case, `Use x` fails.
Users can disambiguate using the `Use (id)+ From ModuleTypeName` syntax.

&nbsp;&nbsp;&nbsp;1a. `Use` (id)+ `From` ModuleTypeName

Like `Use` (id)+, but include the definitions from the explicit module type `ModuleTypeName`.

&nbsp;&nbsp;&nbsp;1b. `Use` `All` `From` ModuleTypeName

`Use` all the definitions (inductives/records and terms with bodies but not axioms) from `ModuleTypeName`.

2. `Provide` Definition x : ty := body.

In the context of a module implementation `ModuleName : ModuleTypeName`,
define `x : ty := body` but additionally check that `ty` unifies with the type assigned to `x`
by `ModuleTypeName`, raising an error if not.

3. `Prove` id.

In the context of a module implementation `ModuleName : ModuleTypeName`,
open `Lemma id : type-of-id`, where `type-of-id` is the type assigned to axiom/parameter `id`
in `ModuleTypeName`.

&nbsp;&nbsp;&nbsp;3a. `Prove` `Instance` id.

Like `Prove`, but open an instance proof instead of a lemma.

# Related discussions

In this related issue: https://github.com/coq/coq/issues/8317, Jason Gross asks about the behavior
of a `Use`-like feature in the context of multiple module type ascriptions:
```
Definition mynat := nat.
Module Type MOD1.
  Definition t := nat.
End MOD1.

Module Type MOD2.
  Definition t := mynat.
End MOD2.

Module Mod1 <: MOD1 <: MOD2.
  Use t.
End Mod1.
Print Mod1.t. (* nat, or mynat? *)
```
(I've updated his example slightly to use the `Use` syntax proposed in this CEP.)

The `Use t` declaration is ambiguous. I propose that it should fail above, such that users
are instead required to disambiguate:

```
Module Mod1 <: MOD1 <: MOD2.
  Use t From MOD1.
End Mod1.
Print Mod1.t. (* nat *)
```

from

```
Module Mod1 <: MOD1 <: MOD2.
  Use t From MOD2.
End Mod1.
Print Mod1.t. (* mynat *)
```

* Related Coq-Club discussions:
  * https://sympa.inria.fr/sympa/arc/coq-club/2018-08/msg00035.html
  * https://sympa.inria.fr/sympa/arc/coq-club/2017-10/msg00036.html

* Other discussion:
  * https://github.com/mit-plv/bedrock2/commit/20d5fac26f#r29468057
