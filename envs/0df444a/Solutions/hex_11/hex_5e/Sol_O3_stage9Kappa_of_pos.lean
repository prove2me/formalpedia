-- Prove2me | solution 1 for O3.stage9Kappa_of_pos
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:24:37.077061+00:00
-- url     : https://prove2.me/submissions/6c92bd23-afe7-4127-afce-73de275ff525

import Definitions.hex_f9.hex_af.Def_O3_Euclidean
import Definitions.hex_c9.hex_84.Def_O3_Stage9Theta
import Theorems.hex_5e.hex_94.Thm_O3_stage9Theta_zero
import Theorems.hex_80.hex_95.Thm_O3_stage9Theta_endpoint
import Theorems.hex_59.hex_28.Thm_O3_stage9Kappa_zero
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
attribute [local simp] O3.stage9Kappa_zero

set_option autoImplicit true
open O3
namespace O3
theorem _root_.solution {n i : ℕ} (hi : 0 < i) :
    stage9Kappa n i =
      (stage9Theta n 0) ^ 2 / (2 * (stage9Theta n i) ^ 2) := by
  simp [stage9Kappa, Nat.ne_of_gt hi]
end O3
