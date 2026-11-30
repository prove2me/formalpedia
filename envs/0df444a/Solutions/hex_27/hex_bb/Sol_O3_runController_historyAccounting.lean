-- Prove2me | solution 1 for O3.runController_historyAccounting
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:37:35.475592+00:00
-- url     : https://prove2.me/submissions/3c12702c-e99a-4c4b-99e6-2720fa64e611

import Definitions.hex_e0.hex_87.Def_O3_Oracle
import Definitions.hex_fb.hex_11.Def_O3_Controller
import Theorems.hex_f6.hex_41.Thm_O3_controllerStep_historyAccounting
import Theorems.hex_a1.hex_42.Thm_O3_lpNorm_neg
import Theorems.hex_6c.hex_88.Thm_O3_lpNorm_zero
import Theorems.hex_f1.hex_ab.Thm_O3_lpPower_neg
import Theorems.hex_ea.hex_cb.Thm_O3_lpPower_zero
import Theorems.hex_cf.hex_31.Thm_O3_pairing_neg_left
import Theorems.hex_b2.hex_5a.Thm_O3_pairing_neg_right
attribute [local simp] O3.lpNorm_neg
attribute [local simp] O3.lpNorm_zero
attribute [local simp] O3.lpPower_neg
attribute [local simp] O3.lpPower_zero
attribute [local simp] O3.pairing_neg_left
attribute [local simp] O3.pairing_neg_right



set_option autoImplicit true
open O3
namespace O3
theorem _root_.solution
    (routine : TrialRoutine d) (cfg : ControllerConfig)
    {fuel : ℕ} {state : ControllerState d} (hstate : state.HistoryAccounting cfg) :
    match runController routine cfg fuel state with
    | .exhausted state' => state'.HistoryAccounting cfg
    | .success finish => finish.HistoryAccounting cfg := by
  induction fuel generalizing state with
  | zero => simpa [runController] using hstate
  | succ fuel ih =>
      have hstep := controllerStep_historyAccounting hstate (currentTrial routine cfg state)
      cases htrans : controllerStep cfg state (currentTrial routine cfg state) with
      | done finish =>
          rw [runController, htrans]
          simpa [htrans] using hstep
      | next state' =>
          rw [runController, htrans]
          apply ih
          simpa [htrans] using hstep
end O3
