-- Prove2me | solution 1 for GlobalTheory.ThLoc.GoodTwo.full_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T19:04:07.243922+00:00
-- url     : https://prove2.me/submissions/3bce8968-4a7a-42b0-ae82-7dac109a8e0b

import Mathlib
import Definitions.hex_71.hex_f3.Def_Formalism_PeriodIntegrals_GoodTwo
import Definitions.hex_78.hex_7e.Def_Formalism_EllipticTorsion_EllipticTorsionProofs_Deuring
import Definitions.hex_de.hex_cf.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_MulStableIntegral
import Definitions.hex_72.hex_eb.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_StatementH
import Definitions.hex_db.hex_2c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DyadicStableLattices_ChainPC
import Definitions.hex_0d.hex_39.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DyadicStableLattices_ExistsNormEqTwoPow
import Definitions.hex_3e.hex_26.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsGoodReductionAlgebraicWeierstrassModel
import Definitions.hex_dd.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ExistsUnitConjugateNormTwoPowerTwoAdic
import Theorems.hex_98.hex_65.Thm_GlobalTheory_ThLoc_GoodTwo_norm_three_padicComplex_two
import Theorems.hex_f6.hex_88.Thm_Formalism_ELL_deuring_invariant
import Theorems.hex_4c.hex_30.Thm_Formalism_ELL_deuring_model
import Theorems.hex_f2.hex_dd.Thm_PI_GoodTwo_AlgebraicValuationTrichotomy_algebraMap_mkO
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] PI.GoodTwo.AlgebraicValuationTrichotomy.algebraMap_mkO



set_option autoImplicit false
noncomputable section
open scoped ComplexConjugate
open Filter Topology
open GlobalTheory GlobalTheory.ThLoc GlobalTheory.ThLoc.GoodTwo
open PI.GoodTwo
open Formalism.L2.Th1.CM (HasCMBy omegaK jInv)
open Formalism.L2.Th1.F (scalePair)
namespace GlobalTheory.ThLoc.GoodTwo
theorem _root_.solution (hS : DeuringScale) (hJ : JUnit) : Full := by
  intro d L hsf hd hL ι
  have hj1 : ‖ι (jInv L)‖ = 1 := hJ d L hsf hd hL ι
  obtain ⟨a, ha, hc4, hΔ⟩ :=
    Formalism.ELL.deuring_model ℂ_[2] norm_three_padicComplex_two (ι (jInv L)) hj1.le
  have hΔ0 : (Formalism.ELL.deuring a).Δ ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hΔ
    norm_num at hΔ
  obtain ⟨c, hc, h4, h6⟩ := hS L ι _ hΔ0 hc4
  have hinv := (Formalism.ELL.deuring_invariant ℂ_[2] a).2
  have hc4n : ‖(Formalism.ELL.deuring a).c₄‖ = 1 := by
    have h := congrArg norm hc4
    rw [norm_pow, norm_mul, hj1, hΔ, one_mul] at h
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by norm_num)).1 h
  have hsub : ‖a ^ 3 - 24‖ ≤ 1 := by
    rw [sub_eq_add_neg]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · rw [norm_pow]
      exact pow_le_one₀ (norm_nonneg _) ha
    · rw [norm_neg]
      exact_mod_cast IsUltrametricDist.norm_natCast_le_one ℂ_[2] 24
  have ha1 : ‖a‖ = 1 := by
    rw [hinv, norm_mul] at hc4n
    have : 1 ≤ ‖a‖ := by
      calc (1 : ℝ) = ‖a‖ * ‖a ^ 3 - 24‖ := hc4n.symm
        _ ≤ ‖a‖ * 1 := mul_le_mul_of_nonneg_left hsub (norm_nonneg _)
        _ = ‖a‖ := mul_one _
    exact le_antisymm ha this
  refine ⟨c, hc, Formalism.ELL.deuring a, ⟨h4, h6⟩, ⟨?_, ?_, ?_, ?_, ?_, hΔ⟩, ?_⟩
  · exact ha
  · simp [Formalism.ELL.deuring]
  · simp [Formalism.ELL.deuring]
  · simp [Formalism.ELL.deuring]
  · simp [Formalism.ELL.deuring]
  · exact ha1
end GlobalTheory.ThLoc.GoodTwo
