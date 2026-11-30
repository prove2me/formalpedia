-- Prove2me | solution 1 for V7.Stage4AboveTwoFinalTrial.gamma_pos
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T11:18:14.247052+00:00
-- url     : https://prove2.me/submissions/69f10a52-b46c-4a5b-96ae-baf5c78541b3

import Definitions.hex_a5.hex_b2.Def_V7_Proofs_Stage4AboveTwoDualPhase_AnalyticPrefix
import Definitions.hex_c6.hex_89.Def_V7_Proofs_Stage3BelowTwoS3F_Machine
import Definitions.hex_e8.hex_a5.Def_V7_Proofs_Stage4AboveTwoFinalTrial_Coefficients
import Theorems.hex_0f.hex_4f.Thm_V7_Stage4AboveTwo_gamma_pos


set_option autoImplicit true
open scoped BigOperators
open V7 V7.Stage4AboveTwoFinalTrial
namespace V7.Stage4AboveTwoFinalTrial
theorem _root_.solution {p eta : ℝ} {n : ℕ} (hp : 2 < p)
    (heta : 0 < eta) (hn : 1 ≤ n) : 0 < aboveGamma p eta n :=
  Stage4AboveTwo.gamma_pos hp heta hn
end V7.Stage4AboveTwoFinalTrial
