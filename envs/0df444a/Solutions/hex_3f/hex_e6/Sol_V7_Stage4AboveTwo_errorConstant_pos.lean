-- Prove2me | solution 1 for V7.Stage4AboveTwo.errorConstant_pos
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T16:24:49.801866+00:00
-- url     : https://prove2.me/submissions/237083cf-c9a7-4733-b00f-23227ea63b4b

import Definitions.hex_a2.hex_90.Def_V7_Proofs_Stage4AboveTwo_Geometry
import Definitions.hex_bc.hex_ed.Def_V7_Proofs_Stage4AboveTwo_Constants
import Theorems.hex_b2.hex_cd.Thm_V7_Stage4AboveTwo_uniformConstant_pos

set_option autoImplicit true
open V7 V7.Stage4AboveTwo
namespace V7.Stage4AboveTwo
theorem _root_.solution {p : ℝ} (hp : 2 < p) :
    0 < aboveErrorConstant p := by
  unfold aboveErrorConstant
  have hbase : 0 < p * aboveUniformConstant p :=
    mul_pos (by linarith) (uniformConstant_pos hp)
  exact mul_pos (div_pos (by linarith) (mul_pos (by norm_num) (by linarith)))
    (Real.rpow_pos_of_pos hbase _)
end V7.Stage4AboveTwo
