-- Prove2me | solution 1 for Cao2026.d4_sq_trace
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T07:42:06.918505+00:00
-- url     : https://prove2.me/submissions/6f6110a6-7a62-4824-9166-55195f0d1560

import Definitions.hex_72.hex_06.Def_Cao2026_Defs
import Mathlib
open Cao2026
theorem solution : (D4 ^ 2).trace = 117 / 50 := by
  simp [D4, pow_two, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_four, Matrix.smul_apply]
  norm_num
