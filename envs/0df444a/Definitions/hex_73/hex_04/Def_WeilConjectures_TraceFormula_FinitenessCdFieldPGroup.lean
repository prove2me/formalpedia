-- Prove2me | Definitions.hex_73.hex_04.Def_WeilConjectures_TraceFormula_FinitenessCdFieldPGroup
-- name    : WeilConjectures_TraceFormula_FinitenessCdFieldPGroup
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T05:09:51.186519+00:00
-- url     : https://prove2.me/theorems/73044f82-f924-5ee5-adfd-2ef73faee0cc
-- title:
--   Galois action on sections over a Galois extension
-- statement:
--   - `restrLCIso`: restriction of a constant sheaf along an étale map is constant.
--   - For $M/E$ finite Galois: `jM` the map $\operatorname{Spec}M\to\operatorname{Spec}E$, and `galAct N` the action of $\mathrm{Gal}(M/E)$ on the sections of $N$ over $\operatorname{Spec}M$.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_26.hex_c3.Def_WeilConjectures_TraceFormula_FinitenessCdFieldConst
import Definitions.hex_e5.hex_3c.Def_WeilConjectures_TraceFormula_FinitenessCdFieldDescent
import Definitions.hex_75.hex_a1.Def_WeilConjectures_TraceFormula_FinitenessCdFieldKummer
import Definitions.hex_f0.hex_32.Def_WeilConjectures_TraceFormula_FinitenessCoverMono

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Galois action on sections over a Galois extension -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite FiniteFields.Etale

namespace WeilConjectures.TraceFormula.Finiteness

open WeilConjectures.Etale WeilConjectures.Etale.GaloisCech WeilConjectures.Etale.LocConstU

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

section RestrLC

variable {X U : Scheme.{0}} (j : U ⟶ X) [AlgebraicGeometry.Etale j]

/-- Restriction of the constant sheaf `A` along an étale map is the constant sheaf `A`. -/
def restrLCIso (A : Ab.{1}) : (restr j).obj (LC (X := X) A) ≅ LC A :=
  ObjectProperty.isoMk _ (NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun _ ↦ rfl))

end RestrLC

variable (E M : Type) [Field E] [Field M] [Algebra E M] [FiniteDimensional E M] [IsGalois E M]

/-- The étale map `Spec M ⟶ Spec E`. -/
abbrev jM : SpecK M ⟶ SpecK E := (etaleObj E M).hom

lemma autHom_mul (σ τ : Gal(M/E)) :
    autHom E E M (σ * τ) = autHom E E M σ ≫ autHom E E M τ := by
  apply MorphismProperty.Over.Hom.ext
  change Spec.map (CommRingCat.ofHom (((σ * τ : Gal(M/E)) : M ≃ₐ[E] M) : M →+* M)) =
    Spec.map (CommRingCat.ofHom ((σ : M ≃ₐ[E] M) : M →+* M)) ≫
      Spec.map (CommRingCat.ofHom ((τ : M ≃ₐ[E] M) : M →+* M))
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  rfl

/-- The action of `Gal(M/E)` on the sections of `N` over `Spec M`. -/
def galAct (N : SmallEtaleAbelianSheaf (SpecK E)) :
    MulAction Gal(M/E) (ToType (N.obj.obj (op (etaleObj E M)))) where
  smul σ s := N.obj.map (autHom E E M σ).op s
  one_smul s := by
    change N.obj.map (autHom E E M 1).op s = s
    rw [autHom_one]
    simp
  mul_smul σ τ s := by
    change N.obj.map (autHom E E M (σ * τ)).op s =
      N.obj.map (autHom E E M σ).op (N.obj.map (autHom E E M τ).op s)
    rw [autHom_mul, op_comp, Functor.map_comp, ConcreteCategory.comp_apply]

end WeilConjectures.TraceFormula.Finiteness


