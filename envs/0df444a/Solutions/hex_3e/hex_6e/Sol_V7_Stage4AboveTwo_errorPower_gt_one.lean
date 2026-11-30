-- Prove2me | solution 1 for V7.Stage4AboveTwo.errorPower_gt_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T16:23:38.400429+00:00
-- url     : https://prove2.me/submissions/19523755-58df-453f-bfcb-34fd239861bd

import Definitions.hex_a2.hex_90.Def_V7_Proofs_Stage4AboveTwo_Geometry
import Definitions.hex_bc.hex_ed.Def_V7_Proofs_Stage4AboveTwo_Constants

set_option autoImplicit true
open V7 V7.Stage4AboveTwo
namespace V7.Stage4AboveTwo
theorem _root_.solution {p : ℝ} (hp : 2 < p) :
    1 < aboveErrorPower p := by
  unfold aboveErrorPower
  rw [lt_div_iff₀ (by linarith : 0 < p - 2)]
  linarith
end V7.Stage4AboveTwo
