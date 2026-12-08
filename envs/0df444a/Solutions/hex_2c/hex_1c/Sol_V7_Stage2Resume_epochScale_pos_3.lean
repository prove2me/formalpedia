-- Prove2me | solution 3 for V7.Stage2Resume.epochScale_pos
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T12:45:34.330335+00:00
-- url     : https://prove2.me/submissions/86ea8726-f6d8-46a1-a877-6bf172a4ddde

import Definitions.hex_4c.hex_0d.Def_V7_Proofs_Stage2_Controller
import Definitions.hex_c1.hex_02.Def_V7_Proofs_Stage2Resume_Positivity
set_option autoImplicit true
open V7
open V7.Stage2Resume
open scoped BigOperators
theorem solution {Ma : ℝ} (hMa : 0 < Ma) (s : ℕ) :
    0 < (2 : ℝ) ^ s * Ma := by
  try intros
  first
  | positivity
  | norm_num
  | omega
  | linarith
  | nlinarith
  | (simp_all; first | positivity | linarith | omega | norm_num | nlinarith)
  | grind
