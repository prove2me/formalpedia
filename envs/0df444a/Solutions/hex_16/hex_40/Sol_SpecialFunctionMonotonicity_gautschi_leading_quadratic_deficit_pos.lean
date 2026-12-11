-- Prove2me | solution 1 for SpecialFunctionMonotonicity.gautschi_leading_quadratic_deficit_pos
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T21:59:55.428148+00:00
-- url     : https://prove2.me/submissions/5aeb3d61-4454-4025-b68d-b2e35c99831b

import Mathlib
import Definitions.hex_b0.hex_4f.Def_SpecialFunctionMonotonicity_9W4B2K
open SpecialFunctionMonotonicity

theorem solution (p d : Int) (hp : 0 < p) (hpd : p < d) :
    0 < p * (d - p) * (2 * d - p) ∧
    p * (d - p) * (2 * d - p) < 2 * d ^ 3 := by
  refine ⟨?_, ?_⟩
  · have : 0 < d - p := by omega
    have : 0 < 2 * d - p := by omega
    positivity
  · nlinarith [mul_pos hp hp, mul_pos hp (by omega : (0:Int) < d), mul_pos (by omega : (0:Int) < d) (by omega : (0:Int) < d), mul_pos (mul_pos hp hp) (by omega : (0:Int) < d), mul_pos (mul_pos hp hp) hp]
