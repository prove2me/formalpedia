-- Prove2me | solution 1 for O3.stage9ActualI_eq_interpolationMargin
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:47:03.45317+00:00
-- url     : https://prove2.me/submissions/e25ab514-429d-4167-941b-a6e1f2000b30

import Definitions.hex_a5.hex_2e.Def_O3_Stage9Execution
import Definitions.hex_0e.hex_16.Def_O3_Stage9Pairing
import Definitions.hex_38.hex_aa.Def_O3_Stage9Certificate
import Definitions.hex_02.hex_f5.Def_O3_Stage9FiniteDataOGMG
import Theorems.hex_af.hex_3e.Thm_O3_Stage2RouteC_lpNorm_two_sq
import Theorems.hex_d6.hex_12.Thm_O3_Stage2RouteD_dualityMap_zero
import Theorems.hex_11.hex_46.Thm_O3_euclideanPhaseTrace_length
import Theorems.hex_35.hex_f7.Thm_O3_euclideanTrialTrace_length
import Theorems.hex_96.hex_68.Thm_O3_finiteDataOGMGTrace_length
import Theorems.hex_a1.hex_42.Thm_O3_lpNorm_neg
import Theorems.hex_36.hex_30.Thm_O3_lpNorm_two_sq_eq_pairing
import Theorems.hex_6c.hex_88.Thm_O3_lpNorm_zero
import Theorems.hex_f1.hex_ab.Thm_O3_lpPower_neg
import Theorems.hex_ea.hex_cb.Thm_O3_lpPower_zero
import Theorems.hex_97.hex_ca.Thm_O3_ogmgAllInterpolationChecks_length
import Theorems.hex_78.hex_d5.Thm_O3_ogmgExecutionTrace_length
import Theorems.hex_34.hex_a7.Thm_O3_ogmgFunctionValue_zero
import Theorems.hex_bc.hex_d5.Thm_O3_ogmgGradient_eq
import Theorems.hex_ba.hex_f5.Thm_O3_ogmgInterpolationCheck_kind
import Theorems.hex_69.hex_c2.Thm_O3_ogmgObservation_gradient
import Theorems.hex_af.hex_93.Thm_O3_ogmgObservation_point
import Theorems.hex_06.hex_c6.Thm_O3_ogmgObservation_value
import Theorems.hex_27.hex_fa.Thm_O3_ogmgPairTerm_self
import Theorems.hex_20.hex_87.Thm_O3_ogmgState_succ_previousV
import Theorems.hex_47.hex_a0.Thm_O3_ogmgState_zero_current
import Theorems.hex_69.hex_da.Thm_O3_ogmgState_zero_previousV
import Theorems.hex_cf.hex_31.Thm_O3_pairing_neg_left
import Theorems.hex_b2.hex_5a.Thm_O3_pairing_neg_right
import Theorems.hex_ce.hex_27.Thm_O3_stage9ExecutionConfig_horizon
import Theorems.hex_f6.hex_d3.Thm_O3_stage9ExecutionConfig_theta
import Theorems.hex_59.hex_28.Thm_O3_stage9Kappa_zero
import Theorems.hex_99.hex_0c.Thm_O3_stage9P_succ
import Theorems.hex_df.hex_17.Thm_O3_stage9P_zero
import Theorems.hex_80.hex_95.Thm_O3_stage9Theta_endpoint
import Theorems.hex_5e.hex_94.Thm_O3_stage9Theta_zero
attribute [local simp] O3.Stage2RouteD.dualityMap_zero
attribute [local simp] O3.euclideanPhaseTrace_length
attribute [local simp] O3.euclideanTrialTrace_length
attribute [local simp] O3.finiteDataOGMGTrace_length
attribute [local simp] O3.lpNorm_neg
attribute [local simp] O3.lpNorm_zero
attribute [local simp] O3.lpPower_neg
attribute [local simp] O3.lpPower_zero
attribute [local simp] O3.ogmgAllInterpolationChecks_length
attribute [local simp] O3.ogmgExecutionTrace_length
attribute [local simp] O3.ogmgFunctionValue_zero
attribute [local simp] O3.ogmgGradient_eq
attribute [local simp] O3.ogmgInterpolationCheck_kind
attribute [local simp] O3.ogmgObservation_gradient
attribute [local simp] O3.ogmgObservation_point
attribute [local simp] O3.ogmgObservation_value
attribute [local simp] O3.ogmgPairTerm_self
attribute [local simp] O3.ogmgState_succ_previousV
attribute [local simp] O3.ogmgState_zero_current
attribute [local simp] O3.ogmgState_zero_previousV
attribute [local simp] O3.pairing_neg_left
attribute [local simp] O3.pairing_neg_right
attribute [local simp] O3.stage9ExecutionConfig_horizon
attribute [local simp] O3.stage9ExecutionConfig_theta
attribute [local simp] O3.stage9Kappa_zero
attribute [local simp] O3.stage9P_succ
attribute [local simp] O3.stage9P_zero
attribute [local simp] O3.stage9Theta_endpoint
attribute [local simp] O3.stage9Theta_zero



set_option autoImplicit true
open scoped BigOperators
open O3
namespace O3
theorem _root_.solution
    (cfg : OGMGExecutionConfig d) (fstar : ℝ) (hM : cfg.M ≠ 0)
    (i j : ℕ) :
    stage9ActualI cfg fstar i j =
      ogmgFunctionValue cfg i - ogmgFunctionValue cfg j -
        pairing (ogmgGradient cfg j)
          ((ogmgState cfg i).current - (ogmgState cfg j).current) -
        (lpNorm 2 (ogmgGradient cfg i - ogmgGradient cfg j)) ^ (2 : ℕ) /
          (2 * cfg.M) := by
  let gi := ogmgGradient cfg i
  let gj := ogmgGradient cfg j
  let ui := (ogmgState cfg i).current
  let uj := (ogmgState cfg j).current
  have hnorm : (lpNorm 2 (gi - gj)) ^ (2 : ℕ) =
      (lpNorm 2 gi) ^ (2 : ℕ) - 2 * pairing gj gi +
        (lpNorm 2 gj) ^ (2 : ℕ) := by
    simp_rw [Stage2RouteC.lpNorm_two_sq]
    unfold pairing
    calc
      (∑ x, (gi - gj) x ^ 2) =
          ∑ x, (gi x ^ 2 - 2 * (gj x * gi x) + gj x ^ 2) := by
            apply Finset.sum_congr rfl
            intro x _
            simp only [Pi.sub_apply]
            ring
      _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib,
          Finset.mul_sum]
  have hpair : pairing gj
      ((ui - cfg.M⁻¹ • gi) - (uj - cfg.M⁻¹ • gj)) =
      pairing gj (ui - uj) - cfg.M⁻¹ * (pairing gj gi - pairing gj gj) := by
    unfold pairing
    calc
      (∑ x, gj x * ((ui x - cfg.M⁻¹ * gi x) -
          (uj x - cfg.M⁻¹ * gj x))) =
          ∑ x, (gj x * (ui x - uj x) -
            cfg.M⁻¹ * (gj x * gi x - gj x * gj x)) := by
              apply Finset.sum_congr rfl
              intro x _
              ring
      _ = (∑ x, gj x * (ui x - uj x)) -
          cfg.M⁻¹ * ((∑ x, gj x * gi x) - ∑ x, gj x * gj x) := by
            rw [Finset.sum_sub_distrib]
            congr 1
            rw [← Finset.mul_sum, Finset.sum_sub_distrib]
  change ogmgFunctionValue cfg i - fstar -
        (lpNorm 2 gi) ^ (2 : ℕ) / (2 * cfg.M) -
      (ogmgFunctionValue cfg j - fstar -
        (lpNorm 2 gj) ^ (2 : ℕ) / (2 * cfg.M)) -
      pairing gj ((ui - cfg.M⁻¹ • gi) - (uj - cfg.M⁻¹ • gj)) = _
  change _ = ogmgFunctionValue cfg i - ogmgFunctionValue cfg j -
      pairing gj (ui - uj) - (lpNorm 2 (gi - gj)) ^ (2 : ℕ) / (2 * cfg.M)
  rw [hnorm, hpair, lpNorm_two_sq_eq_pairing, lpNorm_two_sq_eq_pairing]
  field_simp [hM]
  ring
end O3
