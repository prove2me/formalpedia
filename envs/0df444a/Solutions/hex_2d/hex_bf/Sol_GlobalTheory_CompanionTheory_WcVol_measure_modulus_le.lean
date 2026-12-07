-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.WcVol.measure_modulus_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:04:07.797472+00:00
-- url     : https://prove2.me/submissions/23283367-d228-4111-a916-64904542b6e7

import Mathlib
import Definitions.hex_cb.hex_cd.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_RationalPrimesBelowPlaces
import Definitions.hex_11.hex_40.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_SquareIntegrable_SSmooth
import Definitions.hex_57.hex_69.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TemperedBoundGL2
import Definitions.hex_66.hex_80.Def_GroundTheory_LocalFields_QuadraticAbelian_WeilRepQuadratic
import Definitions.hex_53.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsSmoothCharCompNorm
import Definitions.hex_ed.hex_15.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WcEqZero
import Definitions.hex_1b.hex_4f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeilCharacterTwistNontrivialGalois
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_dc.hex_d5.Thm_GlobalTheory_LBC_IsTwInt_conj
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_a0.hex_95.Thm_GroundTheory_Automorphic_Spherical_DomLE_trans
import Theorems.hex_dc.hex_76.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_trans
import Theorems.hex_23.hex_e7.Thm_GroundTheory_LocalField_FiltrationCocycleLiftCriterion_WeilRep_map_conj_eq
import Theorems.hex_3d.hex_21.Thm_GroundTheory_LocalField_FiltrationCocycleLiftCriterion_WeilRep_modulus_algebraMap
import Theorems.hex_28.hex_1b.Thm_GroundTheory_LocalField_FiltrationCocycleLiftCriterion_WeilRep_modulus_conj
import Theorems.hex_2c.hex_00.Thm_GroundTheory_LocalField_IsUnramified_trans
import Theorems.hex_50.hex_78.Thm_GroundTheory_LocalField_measure_valBall
import Theorems.hex_12.hex_e8.Thm_GroundTheory_LocalField_modulus_of_ne_zero
import Theorems.hex_95.hex_79.Thm_GroundTheory_LocalField_one_lt_residueCard


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3
open GroundTheory.Automorphic.GodementSection (localChar)
open GroundTheory.Global.AdicLiesOver
open scoped ValuativeRel
open GlobalTheory.CompanionTheory.DualHol
open GlobalTheory.CompanionTheory.WcB
open scoped Topology
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WcVol
open GroundTheory.LocalField.FiltrationCocycleLiftCriterion.WeilRep (eq_one_or_eq_conj conj map_conj_eq continuous_conj modulus_algebraMap modulus_conj)
namespace GlobalTheory.CompanionTheory.WcVol
theorem _root_.solution (E : Type) [Field E] [ValuativeRel E] [TopologicalSpace E]
    [IsNonarchimedeanLocalField E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure] (R : ℝ) (hR : 0 < R) :
    μ {w : E | (modulus w : ℝ) ≤ R} ≤
      ENNReal.ofReal ((μ (valBall E 0 : Set E)).toReal * R) := by
  have hq : (1 : ℝ) < (residueCard E : ℝ) := by exact_mod_cast one_lt_residueCard (K := E)
  have hq0 : (0 : ℝ) < (residueCard E : ℝ) := by linarith
  obtain ⟨m, hm1, hm2⟩ := exists_mem_Ico_zpow hR hq
  have hsub : {w : E | (modulus w : ℝ) ≤ R} ⊆ (valBall E (-m) : Set E) := by
    intro w hw
    by_cases hw0 : w = 0
    · rw [hw0]; exact zero_mem _
    · refine SetLike.mem_coe.2 ((mem_valBall_iff_le_ord hw0).2 ?_)
      have h1 : (modulus w : ℝ) = (residueCard E : ℝ) ^ (-ord w) := by
        rw [modulus_of_ne_zero hw0]; push_cast; rfl
      have h2 : (residueCard E : ℝ) ^ (-ord w) < (residueCard E : ℝ) ^ (m + 1) := by
        rw [← h1]; exact lt_of_le_of_lt hw hm2
      have h3 := (zpow_lt_zpow_iff_right₀ hq).1 h2
      omega
  have hc : μ (valBall E 0 : Set E) ≠ ⊤ := (isCompact_valBall 0).measure_lt_top.ne
  refine (measure_mono hsub).trans ?_
  rw [measure_valBall μ (-m), neg_neg]
  have e1 : (((residueCard E : NNReal) ^ m : NNReal) : ENNReal) =
      ENNReal.ofReal ((residueCard E : ℝ) ^ m) := by
    rw [← ENNReal.ofReal_coe_nnreal]; push_cast; rfl
  rw [e1]
  conv_lhs => rw [← ENNReal.ofReal_toReal hc]
  rw [← ENNReal.ofReal_mul (zpow_nonneg hq0.le _)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left hm1 ENNReal.toReal_nonneg
end GlobalTheory.CompanionTheory.WcVol
