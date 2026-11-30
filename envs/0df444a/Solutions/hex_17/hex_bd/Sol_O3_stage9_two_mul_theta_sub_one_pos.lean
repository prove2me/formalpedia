-- Prove2me | solution 1 for O3.stage9_two_mul_theta_sub_one_pos
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:43:23.416624+00:00
-- url     : https://prove2.me/submissions/6aeea9b2-66ea-44b1-862f-626de27dd06c

import Definitions.hex_f9.hex_af.Def_O3_Euclidean
import Definitions.hex_c9.hex_84.Def_O3_Stage9Theta
import Theorems.hex_5e.hex_94.Thm_O3_stage9Theta_zero
import Theorems.hex_80.hex_95.Thm_O3_stage9Theta_endpoint
import Theorems.hex_0c.hex_b9.Thm_O3_thetaStep_gt_half
import Theorems.hex_ad.hex_2d.Thm_O3_thetaZeroStep_gt_half
import Theorems.hex_11.hex_46.Thm_O3_euclideanPhaseTrace_length
import Theorems.hex_35.hex_f7.Thm_O3_euclideanTrialTrace_length
import Theorems.hex_96.hex_68.Thm_O3_finiteDataOGMGTrace_length
import Theorems.hex_a1.hex_42.Thm_O3_lpNorm_neg
import Theorems.hex_6c.hex_88.Thm_O3_lpNorm_zero
import Theorems.hex_f1.hex_ab.Thm_O3_lpPower_neg
import Theorems.hex_ea.hex_cb.Thm_O3_lpPower_zero
import Theorems.hex_cf.hex_31.Thm_O3_pairing_neg_left
import Theorems.hex_b2.hex_5a.Thm_O3_pairing_neg_right
attribute [local simp] O3.euclideanPhaseTrace_length
attribute [local simp] O3.euclideanTrialTrace_length
attribute [local simp] O3.finiteDataOGMGTrace_length
attribute [local simp] O3.lpNorm_neg
attribute [local simp] O3.lpNorm_zero
attribute [local simp] O3.lpPower_neg
attribute [local simp] O3.lpPower_zero
attribute [local simp] O3.pairing_neg_left
attribute [local simp] O3.pairing_neg_right


attribute [local simp] O3.stage9Theta_zero
attribute [local simp] O3.stage9Theta_endpoint

set_option autoImplicit true
open O3
namespace O3
theorem _root_.solution (n i : ℕ) :
    0 < 2 * stage9Theta n i - 1 := by
  by_cases hi : i = 0
  · subst i
    rw [stage9Theta_zero, ogmgThetaZero]
    have h := thetaZeroStep_gt_half (ogmgThetaTail (n - 1))
    linarith
  · rw [stage9Theta, if_neg hi]
    cases hdist : n - i with
    | zero =>
        simp [ogmgThetaTail]
    | succ k =>
        rw [ogmgThetaTail]
        have h := thetaStep_gt_half (ogmgThetaTail k)
        linarith
end O3
