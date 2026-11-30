-- Prove2me | solution 1 for V7.Stage2Resume.epochScale_pos
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T10:57:20.073466+00:00
-- url     : https://prove2.me/submissions/9900d47a-124a-47e3-859a-9891a31e99f8

import Definitions.hex_4c.hex_0d.Def_V7_Proofs_Stage2_Controller
import Definitions.hex_c1.hex_02.Def_V7_Proofs_Stage2Resume_Positivity

set_option autoImplicit true
open V7
open V7.Stage2Resume
open scoped BigOperators
namespace V7.Stage2Resume
theorem _root_.solution {Ma : ℝ} (hMa : 0 < Ma) (s : ℕ) :
    0 < (2 : ℝ) ^ s * Ma :=
  mul_pos (pow_pos (by norm_num) _) hMa
end V7.Stage2Resume
