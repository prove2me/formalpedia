-- Prove2me | Definitions.hex_83.hex_be.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_CohomZeroEquivContinuous
-- name    : Development_AbelianVarietyTheory_Definitions_GaloisGeometry_CohomZeroEquivContinuous
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T18:47:03.09813+00:00
-- url     : https://prove2.me/theorems/83be3dca-79f3-5ee8-abc7-199cfa6beb8a
-- title:
--   Cohom Zero Equiv Continuous
-- statement:
--   Definitions and structural lemmas for Cohom Zero Equiv Continuous, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/CohomZeroEquivContinuous.lean

import Mathlib
import Definitions.hex_d9.hex_6e.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsMatrixForm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite
namespace GlobalTheory.Et.Model
variable {k : Type} [Field k] (Ω : Type) [Field Ω] [Algebra k Ω]
variable (R : Type) [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]
theorem coefPre_isSheaf : Presheaf.IsSheaf Scheme.proetaleTopology.{0} (coefPre R) := by
  haveI : ReflectsLimitsOfSize.{0, 1} (forget (ModuleCat.{1} (ULift.{1} R))) :=
    reflectsLimitsOfSize_shrink.{1, 0, 0, 1} _
  apply Presheaf.isSheaf_of_isSheaf_comp _ _ (forget (ModuleCat.{1} (ULift.{1} R)))
  have h := (isSheaf_fpqcTopology_continuousMapPresheaf.{0} R).of_le Scheme.proetaleTopology_le_fpqcTopology
  have e : coefPre R ⋙ forget (ModuleCat.{1} (ULift.{1} R)) = continuousMapPresheaf.{0} R ⋙ uliftFunctor.{1} := rfl
  rw [e]
  exact Presheaf.isSheaf_comp_of_isSheaf _ _ _ h
def coefIso : coef R ≅ (⟨coefPre R, coefPre_isSheaf R⟩ : Shv R) :=
  (asIso (sheafificationAdjunction Scheme.proetaleTopology.{0} (ModuleCat.{1} (ULift.{1} R))).counit).app
    ⟨coefPre R, coefPre_isSheaf R⟩
def homEquiv (X : Scheme.{0}) : ((freeOn R).obj X ⟶ coef R) ≃ C(X, R) := by
  refine (Iso.homCongr (Iso.refl _) (coefIso R)).trans ?_
  refine ((sheafificationAdjunction _ _).homEquiv _ _).trans ?_
  refine (((ModuleCat.adj (ULift.{1} R)).whiskerRight (C := Scheme.{0}ᵒᵖ)).homEquiv _ _).trans ?_
  refine uliftYonedaEquiv.trans ?_
  exact Equiv.ulift
def cohomZeroEquivContinuous (X : Scheme.{0}) : H R 0 X ≃ C(X, R) :=
  Abelian.Ext.homEquiv₀.trans (homEquiv R X)
theorem cohomZero_nontrivial (X : Scheme.{0}) [Nonempty X] [Nontrivial R] : Nontrivial (H R 0 X) :=
  (cohomZeroEquivContinuous R X).nontrivial
example : Nontrivial (H ℤ_[3] 0 (Spec (CommRingCat.of ℚ))) := cohomZero_nontrivial _ _
example : Nontrivial (H (ZMod 5) 0 (Spec (CommRingCat.of ℚ))) := by
  haveI : Fact (1 < 5) := ⟨by norm_num⟩
  exact cohomZero_nontrivial _ _
end GlobalTheory.Et.Model


