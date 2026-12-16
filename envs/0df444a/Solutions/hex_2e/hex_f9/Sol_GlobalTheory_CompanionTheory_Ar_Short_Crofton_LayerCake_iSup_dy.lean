-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Short.Crofton.LayerCake.iSup_dy
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T14:56:51.580239+00:00
-- url     : https://prove2.me/submissions/36cd7fc0-4ed9-4ab1-89b9-ebf67812d9d7

import Mathlib
import Definitions.hex_3c.hex_68.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_IsScaleStable
import Definitions.hex_cd.hex_03.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_RandomSetSumExpectation
import Theorems.hex_46.hex_b9.Thm_GlobalTheory_CompanionTheory_Ar_Short_Crofton_LayerCake_lay_le
import Theorems.hex_e3.hex_cf.Thm_GlobalTheory_CompanionTheory_Ar_Short_Crofton_LayerCake_le_lay_add_one
import Theorems.hex_ff.hex_a6.Thm_GlobalTheory_CompanionTheory_Ar_Short_Crofton_LayerCake_inv_mul_cancel_two_pow
import Theorems.hex_79.hex_78.Thm_GroundTheory_Automorphic_IsCongr_symm
import Theorems.hex_fd.hex_c2.Thm_GroundTheory_Automorphic_LocCongr_symm
import Theorems.hex_e4.hex_42.Thm_GroundTheory_Automorphic_SqNorm_symm
import Theorems.hex_98.hex_11.Thm_GroundTheory_LocalField_CongrData_add
import Theorems.hex_3d.hex_56.Thm_GroundTheory_LocalField_IsCharacter_add
import Theorems.hex_1a.hex_dd.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_FibreReduction_ZeroOrHomog_add_3c6070472861
import Theorems.hex_71.hex_ef.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenOnFibres_IsRep_add_c719c188ed8b
import Theorems.hex_d6.hex_bf.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_LiftBirationalAmple_IsRatio_add_865ac952e76e
import Theorems.hex_c9.hex_80.Thm_P2M_GroundTheory_Heights__Heights_RestTerms_Comb_IsAlt_add_0410d0a13fef
import Theorems.hex_1e.hex_66.Thm_P2M_GroundTheory_Heights__Heights_Targets_CurveIndexLinear_add_e19dd014d806


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory.Heights₂.Heights MeasureTheory MvPolynomial Matrix GlobalTheory.CompanionTheory.Ar.Short.Crofton
open scoped ENNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Short GlobalTheory.CompanionTheory.Ar.Short.Crofton GlobalTheory.CompanionTheory.Ar.Short.Crofton.LayerCake
namespace GlobalTheory.CompanionTheory.Ar.Short.Crofton.LayerCake
theorem _root_.solution (x : ℝ≥0∞) : ⨆ k, dy k x = x := by
  refine le_antisymm (iSup_le fun k => ?_) ?_
  · calc dy k x ≤ (2 ^ k : ℝ≥0∞)⁻¹ * (2 ^ k * x) := by
          rw [dy]; gcongr; exact lay_le _
      _ = x := inv_mul_cancel_two_pow k x
  · have hb : ∀ k : ℕ, x ≤ (⨆ j, dy j x) + (2 : ℝ≥0∞)⁻¹ ^ k := by
      intro k
      calc x = (2 ^ k : ℝ≥0∞)⁻¹ * (2 ^ k * x) := (inv_mul_cancel_two_pow k x).symm
        _ ≤ (2 ^ k : ℝ≥0∞)⁻¹ * (lay (2 ^ k * x) + 1) := by
            gcongr; exact le_lay_add_one _
        _ = dy k x + (2 : ℝ≥0∞)⁻¹ ^ k := by rw [mul_add, mul_one, ENNReal.inv_pow, dy, ENNReal.inv_pow]
        _ ≤ _ := by gcongr; exact le_iSup (fun j => dy j x) k
    have ht : Filter.Tendsto (fun k : ℕ => (⨆ j, dy j x) + (2 : ℝ≥0∞)⁻¹ ^ k) Filter.atTop
        (nhds ((⨆ j, dy j x) + 0)) :=
      tendsto_const_nhds.add (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one
        (ENNReal.inv_lt_one.2 (by norm_num)))
    rw [add_zero] at ht
    exact ge_of_tendsto' ht hb
end GlobalTheory.CompanionTheory.Ar.Short.Crofton.LayerCake
