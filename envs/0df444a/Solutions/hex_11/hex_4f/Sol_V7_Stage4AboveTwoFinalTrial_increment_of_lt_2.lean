-- Prove2me | solution 2 for V7.Stage4AboveTwoFinalTrial.increment_of_lt
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T17:16:23.919568+00:00
-- url     : https://prove2.me/submissions/ec712399-de4a-42a9-96f2-e6745eb069ee

import Definitions.hex_a5.hex_b2.Def_V7_Proofs_Stage4AboveTwoDualPhase_AnalyticPrefix
import Definitions.hex_c6.hex_89.Def_V7_Proofs_Stage3BelowTwoS3F_Machine
import Definitions.hex_e8.hex_a5.Def_V7_Proofs_Stage4AboveTwoFinalTrial_Coefficients
import Theorems.hex_4f.hex_73.Thm_V7_Stage3BelowTwoS3F_increment_of_lt
attribute [local simp] V7.Stage3BelowTwoS3F.increment_of_lt


set_option autoImplicit true
open scoped BigOperators
open V7 V7.Stage4AboveTwoFinalTrial
theorem solution {p eta : ℝ} {n k : ℕ} (hk : k < n) :
    increment p eta n k = weight p eta n k -
      (if k = 0 then 0 else weight p eta n (k - 1)) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
