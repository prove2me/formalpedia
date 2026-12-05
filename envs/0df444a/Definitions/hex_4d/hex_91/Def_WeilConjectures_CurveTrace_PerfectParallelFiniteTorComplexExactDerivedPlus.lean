-- Prove2me | Definitions.hex_4d.hex_91.Def_WeilConjectures_CurveTrace_PerfectParallelFiniteTorComplexExactDerivedPlus
-- name    : WeilConjectures_CurveTrace_PerfectParallelFiniteTorComplexExactDerivedPlus
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-30T14:38:59.142176+00:00
-- url     : https://prove2.me/theorems/4d91e700-b0db-5ceb-b9a5-6bea7c07b5fa
-- title:
--   The derived functor of an exact functor restricted to bounded-below derived categories
-- statement:
--   Let $F:\mathcal C\to\mathcal D$ be an exact additive functor between abelian categories with derived categories. Mathlib's induced functor $D(F):D(\mathcal C)\to D(\mathcal D)$ sends bounded-below objects to bounded-below objects (`exactDerivedPlusSupported`); `exactDerivedPlusFunctor F`: $D^+(\mathcal C)\to D^+(\mathcal D)$ is its restriction, with `exactDerivedPlusFactors` identifying its composite with the inclusion $D^+\subseteq D$.
-- source:
--   Auxiliary material of this formalization (homological algebra), with no single counterpart in the literature. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
import Mathlib.Algebra.Homology.DerivedCategory.Plus

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The derived functor of an exact functor restricted to bounded-below derived categories -/

noncomputable section
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits HomologicalComplex
namespace WeilConjectures.CurveTrace.CoefficientComplex
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 500000
universe u₁ u₂ v₁ v₂
variable {C : Type u₁} {D : Type u₂} [CategoryTheory.Category.{v₁} C] [CategoryTheory.Category.{v₂} D]
  [Abelian C] [Abelian D] [HasDerivedCategory C] [HasDerivedCategory D]
  (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]

theorem exactDerivedPlusSupported (K : DerivedCategory.Plus C) :
    DerivedCategory.TStructure.t.plus ((DerivedCategory.Plus.ι ⋙ F.mapDerivedCategory).obj K) := by
  obtain ⟨a, ha⟩ := K.property
  letI := ha
  obtain ⟨L, hL, ⟨e⟩⟩ := DerivedCategory.exists_iso_Q_obj_of_isGE K.obj a
  letI := hL
  let M := (F.mapHomologicalComplex (ComplexShape.up ℤ)).obj L
  have hM : CochainComplex.IsStrictlyGE M a := by
    rw [CochainComplex.isStrictlyGE_iff]
    intro i hi
    exact F.map_isZero (L.isZero_of_isStrictlyGE a i hi)
  letI := hM
  have hm : DerivedCategory.TStructure.t.plus (DerivedCategory.Q.obj M) := ⟨a, inferInstance⟩
  exact DerivedCategory.TStructure.t.plus.prop_of_iso
    ((F.mapDerivedCategoryFactors.app L).symm ≪≫ F.mapDerivedCategory.mapIso e.symm) hm

/-- The functor `D⁺(𝒞) ⥤ D⁺(𝒟)` induced by an exact functor. -/
def exactDerivedPlusFunctor : DerivedCategory.Plus C ⥤ DerivedCategory.Plus D :=
  DerivedCategory.TStructure.t.plus.lift (DerivedCategory.Plus.ι ⋙ F.mapDerivedCategory)
    (exactDerivedPlusSupported F)

/-- Compatibility of `exactDerivedPlusFunctor` with the inclusions `D⁺ ⊆ D`. -/
def exactDerivedPlusFactors : exactDerivedPlusFunctor F ⋙ DerivedCategory.Plus.ι ≅
    DerivedCategory.Plus.ι ⋙ F.mapDerivedCategory :=
  DerivedCategory.TStructure.t.plus.liftCompιIso (DerivedCategory.Plus.ι ⋙ F.mapDerivedCategory)
    (exactDerivedPlusSupported F)

end WeilConjectures.CurveTrace.CoefficientComplex


