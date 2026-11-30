-- Prove2me | solution 1 for GlobalTheory.FracBd.good_C
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T16:11:04.479702+00:00
-- url     : https://prove2.me/submissions/b99934dd-0bc4-4bf0-81a0-46d7bc17b670

import Mathlib
import Definitions.hex_cb.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ApplyEqOfMemAdjoin
import Definitions.hex_1e.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsTopWTopWOfExists
import Definitions.hex_30.hex_67.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SiegelUnitInTowerAnEqSiegelUnitOnComplex
import Definitions.hex_ce.hex_16.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SiegelUnitQExpansionCoefficientsStatement
import Definitions.hex_27.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SiegelUnitInTowerSlActionRowVectorStatement
import Definitions.hex_20.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasQExpansionOfLevelCoeffAndFunctionUnique
import Definitions.hex_a4.hex_62.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SiegelUnitJPolynomialBoundedDenominators

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped MatrixGroups UpperHalfPlane
open GlobalTheory.KZ GlobalTheory.Glue GlobalTheory.K5 GlobalTheory.KummerEisensteinGalois GlobalTheory.Sieg
open GlobalTheory GlobalTheory.FracBd
variable {Ω : Type} [Field Ω] [Algebra ℚ Ω]
namespace GlobalTheory.FracBd
theorem _root_.solution [Algebra.IsAlgebraic ℚ Ω] (c : Ω) : Good (algebraMap Ω (HahnSeries ℚ Ω) c) := by
  classical
  have hc : IsAlgebraic ℤ c := (IsFractionRing.isAlgebraic_iff ℤ ℚ Ω).2 (Algebra.IsAlgebraic.isAlgebraic c)
  obtain ⟨y, hy0, hy⟩ := hc.exists_integral_multiple
  have hyc : IsIntegral ℤ ((y.natAbs : Ω) * c) := by
    rw [zsmul_eq_mul] at hy
    rcases Int.natAbs_eq y with e | e
    · rw [e] at hy; simpa using hy
    · rw [e] at hy
      have := hy.neg
      simpa using this
  refine ⟨{c}, y.natAbs, Int.natAbs_pos.2 hy0, fun r => ?_⟩
  have hcoef : (algebraMap Ω (HahnSeries ℚ Ω) c).coeff r = if r = 0 then c else 0 := by
    have e : algebraMap Ω (HahnSeries ℚ Ω) c = HahnSeries.C c := by
      rw [HahnSeries.algebraMap_apply']
      simp
    rw [e]
    by_cases hr : r = 0 <;> simp [hr]
  rw [hcoef]
  split_ifs
  · exact ⟨IntermediateField.subset_adjoin ℚ _ (by simp), hyc⟩
  · exact ⟨zero_mem _, by simpa using (isIntegral_zero : IsIntegral ℤ (0 : Ω))⟩
end GlobalTheory.FracBd
