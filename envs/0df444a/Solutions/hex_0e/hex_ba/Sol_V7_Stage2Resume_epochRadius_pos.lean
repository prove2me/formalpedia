-- Prove2me | solution 1 for V7.Stage2Resume.epochRadius_pos
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T11:43:26.998845+00:00
-- url     : https://prove2.me/submissions/fbcbec87-9df8-4f87-bdf0-d0bd882295dc

import Definitions.hex_4c.hex_0d.Def_V7_Proofs_Stage2_Controller
import Definitions.hex_c1.hex_02.Def_V7_Proofs_Stage2Resume_Positivity
import Theorems.hex_2c.hex_1c.Thm_V7_Stage2Resume_epochScale_pos

set_option autoImplicit true
open V7
open V7.Stage2Resume
open scoped BigOperators
namespace V7.Stage2Resume
theorem _root_.solution {G Ma : ℝ} (hG : 0 < G) (hMa : 0 < Ma)
    (s j : ℕ) :
    0 < (2 : ℝ) ^ j * G / ((2 : ℝ) ^ s * Ma) :=
  div_pos (mul_pos (pow_pos (by norm_num) _) hG) (epochScale_pos hMa s)
end V7.Stage2Resume
