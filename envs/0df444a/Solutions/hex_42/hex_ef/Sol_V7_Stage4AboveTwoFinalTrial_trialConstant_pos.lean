-- Prove2me | solution 1 for V7.Stage4AboveTwoFinalTrial.trialConstant_pos
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T13:17:55.19885+00:00
-- url     : https://prove2.me/submissions/d88885d1-01f1-48d9-a1da-3921cf0db477

import Definitions.hex_54.hex_34.Def_V7_Proofs_Stage4AboveTwoFinalTrial_Certificate
import Definitions.hex_da.hex_d3.Def_V7_Proofs_Stage4AboveTwoFinalTrial_Bounds
import Theorems.hex_b6.hex_1f.Thm_V7_Stage4AboveTwo_hpConstant_pos
import Theorems.hex_18.hex_74.Thm_V7_Stage4AboveTwo_jpConstant_pos


set_option autoImplicit true
open V7 V7.Stage4AboveTwoFinalTrial
namespace V7.Stage4AboveTwoFinalTrial
theorem _root_.solution (p : ℝ) (hp : 2 < p) : 0 < trialConstant p := by
  unfold trialConstant
  have hH : 0 ≤ aboveHp p ^ (p / (p + 2)) :=
    Real.rpow_nonneg (Stage4AboveTwo.hpConstant_pos hp).le _
  have hJ : 0 ≤ aboveJp p ^ (p / (p + 2)) :=
    Real.rpow_nonneg (Stage4AboveTwo.jpConstant_pos hp).le _
  linarith
end V7.Stage4AboveTwoFinalTrial
