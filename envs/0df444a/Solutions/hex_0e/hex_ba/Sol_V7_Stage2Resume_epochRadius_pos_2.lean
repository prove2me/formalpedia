-- Prove2me | solution 2 for V7.Stage2Resume.epochRadius_pos
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T12:58:00.521358+00:00
-- url     : https://prove2.me/submissions/cd34372b-b2ab-4999-bab1-a12aa6f15e63

import Definitions.hex_4c.hex_0d.Def_V7_Proofs_Stage2_Controller
import Definitions.hex_c1.hex_02.Def_V7_Proofs_Stage2Resume_Positivity
set_option autoImplicit true
open V7
open V7.Stage2Resume
open scoped BigOperators
theorem solution {G Ma : ℝ} (hG : 0 < G) (hMa : 0 < Ma)
    (s j : ℕ) :
    0 < (2 : ℝ) ^ j * G / ((2 : ℝ) ^ s * Ma) := by
  try intros
  first
  | positivity
  | norm_num
  | omega
  | linarith
  | nlinarith
  | (simp_all; first | positivity | linarith | omega | norm_num | nlinarith)
  | grind
