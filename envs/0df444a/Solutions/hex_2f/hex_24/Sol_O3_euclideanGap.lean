-- Prove2me | solution 1 for O3.euclideanGap
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:48:45.24831+00:00
-- url     : https://prove2.me/submissions/f8fe2979-892a-4722-b03d-c070a40a02fa

import Definitions.hex_99.hex_80.Def_O3_Stage8EuclideanPhase
import Definitions.hex_e2.hex_0a.Def_O3_Stage8EuclideanRadius
import Definitions.hex_eb.hex_e9.Def_O3_Stage8EuclideanGap
import Theorems.hex_30.hex_12.Thm_O3_euclideanEstimateFunction_le_model
import Theorems.hex_c1.hex_af.Thm_O3_euclideanEstimate_potential
import Theorems.hex_d6.hex_12.Thm_O3_Stage2RouteD_dualityMap_zero
import Theorems.hex_d9.hex_c8.Thm_O3_Stage8EuclideanRadius_exists_minimizer_within
import Theorems.hex_89.hex_75.Thm_O3_euclideanA_pos_of_one_le
import Theorems.hex_d0.hex_93.Thm_O3_euclideanA_quadratic_lower
import Theorems.hex_04.hex_f3.Thm_O3_euclideanA_succ
import Theorems.hex_e8.hex_19.Thm_O3_euclideanA_zero
import Theorems.hex_c8.hex_70.Thm_O3_euclideanEstimateMinimum_le_function
import Theorems.hex_c9.hex_ac.Thm_O3_euclideanEstimateState_zero
import Theorems.hex_80.hex_a1.Thm_O3_euclideanGap_scalar
import Theorems.hex_11.hex_46.Thm_O3_euclideanPhaseTrace_length
import Theorems.hex_35.hex_f7.Thm_O3_euclideanTrialTrace_length
import Theorems.hex_96.hex_68.Thm_O3_finiteDataOGMGTrace_length
import Theorems.hex_a1.hex_42.Thm_O3_lpNorm_neg
import Theorems.hex_cc.hex_16.Thm_O3_lpNorm_nonneg
import Theorems.hex_6c.hex_88.Thm_O3_lpNorm_zero
import Theorems.hex_f1.hex_ab.Thm_O3_lpPower_neg
import Theorems.hex_ea.hex_cb.Thm_O3_lpPower_zero
import Theorems.hex_cf.hex_31.Thm_O3_pairing_neg_left
import Theorems.hex_b2.hex_5a.Thm_O3_pairing_neg_right
attribute [local simp] O3.Stage2RouteD.dualityMap_zero
attribute [local simp] O3.euclideanA_succ
attribute [local simp] O3.euclideanA_zero
attribute [local simp] O3.euclideanEstimateState_zero
attribute [local simp] O3.euclideanPhaseTrace_length
attribute [local simp] O3.euclideanTrialTrace_length
attribute [local simp] O3.finiteDataOGMGTrace_length
attribute [local simp] O3.lpNorm_neg
attribute [local simp] O3.lpNorm_zero
attribute [local simp] O3.lpPower_neg
attribute [local simp] O3.lpPower_zero
attribute [local simp] O3.pairing_neg_left
attribute [local simp] O3.pairing_neg_right



set_option autoImplicit true
open O3
namespace O3
theorem _root_.solution : EuclideanGapStatement := by
  intro d P M D m hM hm haccepted hDR
  have hinvariant := euclideanEstimate_potential P hM m haccepted
  refine ⟨hinvariant, ?_⟩
  obtain ⟨xclose, hxclose, hcloseD⟩ :=
    Stage8EuclideanRadius.exists_minimizer_within P hDR
  have hD : 0 ≤ D := le_trans (lpNorm_nonneg 2 (xclose - P.x0)) hcloseD
  have hA : 0 < euclideanA m := euclideanA_pos_of_one_le hm
  have hmodel := euclideanEstimateFunction_le_model P hM m xclose
  have hmin := euclideanEstimateMinimum_le_function P hM m xclose
  have heval : euclideanEstimateMinimum P M m ≤
      M / 2 * D ^ 2 + euclideanA m * P.f xclose := by
    have hsq : (lpNorm 2 (xclose - P.x0)) ^ (2 : ℕ) ≤ D ^ 2 := by
      nlinarith [lpNorm_nonneg 2 (xclose - P.x0)]
    exact hmin.trans (hmodel.trans (by nlinarith))
  have hgapClose :
      P.f (euclideanEstimateState P M m).accelerated - P.f xclose ≤
        M * D ^ 2 / (2 * euclideanA m) := by
    rw [le_div_iff₀ (mul_pos (by norm_num) hA)]
    nlinarith
  intro xstar hxstar
  have hopt : P.f xstar = P.f xclose := by
    exact le_antisymm (hxstar xclose) (hxclose xstar)
  have hfirst :
      P.f (euclideanEstimateState P M m).accelerated - P.f xstar ≤
        M * D ^ 2 / (2 * euclideanA m) := by
    simpa only [hopt] using hgapClose
  refine ⟨hfirst, ?_⟩
  exact euclideanGap_scalar M D
    (P.f (euclideanEstimateState P M m).accelerated - P.f xstar)
    (euclideanA m) m hM hD hm (euclideanA_quadratic_lower hm) hfirst
end O3
