-- Prove2me | Definitions.hex_c9.hex_44.Def_WeilConjectures_CurveTrace_PerfectFiniteHomEquations
-- name    : WeilConjectures_CurveTrace_PerfectFiniteHomEquations
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-30T14:38:49.912158+00:00
-- url     : https://prove2.me/theorems/c944ed6a-39d8-5c28-bba6-a88ae0c99c09
-- title:
--   Additive equivariant maps from a finite group module, as a kernel between finite powers
-- statement:
--   Let $\mathcal C$ be an abelian category, $G$ a finite monoid, $M$ a finite abelian group with an action $\sigma:G\to\operatorname{End}(M)$, and $A$ an object of $\mathcal C$ with a $G$-action (Mathlib's `Action C G`).
--   - `powerFunctor I`: $A\mapsto A^I$ for a finite set $I$ (additive).
--   - `Relations G M` indexes the equations of an additive equivariant map $M\to A$: value $0$ at $0$, additivity $x_{a+b}=x_a+x_b$, equivariance $x_{\sigma(g)a}=\rho(g)\,x_a$; `relation` and `relationMap` $A^M\to A^{\mathrm{Relations}}$ express them.
--   - `functor σ`: $A\mapsto\ker(A^M\to A^{\mathrm{Relations}})$, the object of additive $G$-equivariant maps $M\to A$, additive in $A$; if $n$ kills $A$, it kills this object.
-- source:
--   Auxiliary material of this formalization (homological algebra), with no single counterpart in the literature. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib.CategoryTheory.Action.Limits
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Finite.Sum
import Mathlib.Data.Fintype.Option

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Additive equivariant maps from a finite group module, as a kernel between finite powers -/

noncomputable section
open CategoryTheory CategoryTheory.Limits

namespace WeilConjectures.CurveTrace.FiniteHom

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {C : Type*} [Category* C] [Abelian C]
  {G M : Type} [Monoid G] [Finite G] [AddCommGroup M] [Finite M]

/-- Indices of the equations of an additive equivariant map: zero, additivity, equivariance. -/
abbrev Relations (G M : Type) := Option ((M × M) ⊕ (G × M))

/-- The functor `A ↦ A^I` for a finite index set `I`. -/
def powerFunctor (I : Type) [Finite I] : Action C G ⥤ C where
  obj A := ∏ᶜ fun _ : I => A.V
  map f := Limits.Pi.map fun _ : I => f.hom
  map_id A := by apply Pi.hom_ext; intro i; simp
  map_comp f g := by apply Pi.hom_ext; intro i; simp

/-- The power functor is additive. -/
instance additive_powerFunctor (I : Type) [Finite I] : (powerFunctor (C := C) (G := G) I).Additive where
  map_add := by
    intro A B f g
    apply Pi.hom_ext
    intro i
    simp [powerFunctor, Preadditive.add_comp, Preadditive.comp_add]

variable (σ : G →* AddMonoid.End M)

/-- The equation indexed by a relation, as a map `A^M ⟶ A`. -/
def relation (A : Action C G) : Relations G M → ((∏ᶜ fun _ : M => A.V) ⟶ A.V)
  | none => Pi.π (fun _ : M => A.V) 0
  | some (.inl (a, b)) => Pi.π (fun _ : M => A.V) (a + b) -
      Pi.π (fun _ : M => A.V) a - Pi.π (fun _ : M => A.V) b
  | some (.inr (g, a)) => Pi.π (fun _ : M => A.V) (σ g a) -
      Pi.π (fun _ : M => A.V) a ≫ A.ρ g

/-- All the equations, as a map `A^M ⟶ A^Relations`. -/
def relationMap (A : Action C G) :
    (powerFunctor (C := C) (G := G) M).obj A ⟶
      (powerFunctor (C := C) (G := G) (Relations G M)).obj A :=
  Pi.lift (relation σ A)

theorem relation_natural {A B : Action C G} (f : A ⟶ B) :
    (powerFunctor M).map f ≫ relationMap σ B =
      relationMap σ A ≫ (powerFunctor (Relations G M)).map f := by
  apply Pi.hom_ext
  intro i
  cases i with
  | none => simp [powerFunctor, relationMap, relation]
  | some i =>
    cases i with
    | inl ab =>
      simp [powerFunctor, relationMap, relation, Preadditive.comp_sub, Preadditive.sub_comp]
    | inr ga =>
      simp [powerFunctor, relationMap, relation, Preadditive.comp_sub, Preadditive.sub_comp,
        Category.assoc, ← f.comm ga.1]

/-- The object of additive `G`-equivariant maps `M → A`, as a kernel. -/
def functor : Action C G ⥤ C where
  obj A := kernel (relationMap σ A)
  map {A B} f := kernel.map _ _ ((powerFunctor M).map f)
    ((powerFunctor (Relations G M)).map f) (relation_natural σ f).symm
  map_id A := by
    apply (cancel_mono (kernel.ι (relationMap σ A))).1
    simp
  map_comp f g := by
    apply (cancel_mono (kernel.ι (relationMap σ _))).1
    simp

/-- The functor of additive equivariant maps is additive. -/
instance additive_functor : (functor (C := C) σ).Additive where
  map_add := by
    intro A B f g
    apply (cancel_mono (kernel.ι (relationMap σ B))).1
    simp [functor, Preadditive.add_comp, Preadditive.comp_add]

@[reassoc (attr := simp)] theorem map_ι {A B : Action C G} (f : A ⟶ B) :
    (functor σ).map f ≫ kernel.ι (relationMap σ B) =
      kernel.ι (relationMap σ A) ≫ (powerFunctor M).map f := by
  exact kernel.lift_ι _ _ _

@[reassoc] theorem map_ι_π {A B : Action C G} (f : A ⟶ B) (i : M) :
    (functor σ).map f ≫ kernel.ι (relationMap σ B) ≫ Pi.π (fun _ : M => B.V) i =
      (kernel.ι (relationMap σ A) ≫ Pi.π (fun _ : M => A.V) i) ≫ f.hom := by
  rw [map_ι_assoc]
  simp [powerFunctor, Category.assoc]

theorem killed (n : ℕ) (A : Action C G) (hn : n • 𝟙 A.V = 0) :
    n • 𝟙 ((functor σ).obj A) = 0 := by
  have hA : n • 𝟙 A = 0 := by
    apply (Action.forget C G).map_injective
    simpa using hn
  rw [← (functor σ).map_id, ← Functor.map_nsmul, hA, Functor.map_zero]

end WeilConjectures.CurveTrace.FiniteHom


