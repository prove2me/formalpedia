-- Prove2me | solution 1 for O3.controllerStep_done_queried
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:35:10.797937+00:00
-- url     : https://prove2.me/submissions/86a07689-33a9-43f9-a269-bc8fb99a084b

import Definitions.hex_e0.hex_87.Def_O3_Oracle
import Definitions.hex_fb.hex_11.Def_O3_Controller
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
    {cfg : ControllerConfig} {state : ControllerState d}
    {report : TrialReport d} {finish : ControllerFinish d}
    (hvalid : TrialValid oracle gradientSize cfg.eps L R
      (state.scale cfg) (state.radius cfg) report)
    (hdone : controllerStep cfg state report = .done finish) :
    WasQueried report.observations finish.point ∧
      gradientSize (oracle.gradient finish.point) ≤ cfg.eps := by
  cases hout : report.outcome with
  | success x =>
      simp [controllerStep, hout] at hdone
      subst finish
      exact ⟨by simpa [TrialReport.OutcomeRecorded, hout] using hvalid.2.1,
        by simpa [TrialValid, hout] using hvalid.2.2⟩
  | scale kind => simp [controllerStep, hout] at hdone
  | radius x => simp [controllerStep, hout] at hdone
end O3
