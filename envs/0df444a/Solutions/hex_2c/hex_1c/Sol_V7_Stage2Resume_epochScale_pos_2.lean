-- Prove2me | solution 2 for V7.Stage2Resume.epochScale_pos
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T09:15:44.273482+00:00
-- url     : https://prove2.me/submissions/ac950b6c-2413-4619-b1be-9078ef85d476

import Definitions.hex_4c.hex_0d.Def_V7_Proofs_Stage2_Controller
import Definitions.hex_c1.hex_02.Def_V7_Proofs_Stage2Resume_Positivity
set_option autoImplicit true
open V7
open V7.Stage2Resume
open scoped BigOperators
theorem solution {Ma : ℝ} (hMa : 0 < Ma) (s : ℕ) :
    0 < (2 : ℝ) ^ s * Ma := by 
  first | positivity | (intros; positivity) | simp | simp_all | omega | linarith
