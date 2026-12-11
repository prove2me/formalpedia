-- Prove2me | solution 2 for StrassenSpectrumObstruction.c7_chebyshev_12digit_rational_bracket
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T19:49:00.467464+00:00
-- url     : https://prove2.me/submissions/65f02016-6a14-400c-80ac-f417f10a554a

import Mathlib
import Definitions.hex_be.hex_b4.Def_StrassenSpectrumObstruction_81X8ZP

open StrassenSpectrumObstruction
theorem solution :
    cheb7Num 900968867902 1000000000000 < 0 ∧
    0 < cheb7Num 900968867903 1000000000000 ∧
    (∀ a b : Int, 0 < b → 9 * b ≤ 10 * a → 0 < 24 * a ^ 2 - 8 * a * b - 4 * b ^ 2) ∧
    (∀ a1 b1 a2 b2 : Int, 0 < a1 → 0 < b1 → 0 < a2 → 0 < b2 →
      a1 * b2 < a2 * b1 → (7 * a1) * (b2 + a2) < (7 * a2) * (b1 + a1)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold cheb7Num; norm_num
  · unfold cheb7Num; norm_num
  · intro a b hb h
    nlinarith [mul_pos hb hb, mul_nonneg hb.le (sub_nonneg.mpr h)]
  · intro a1 b1 a2 b2 _ _ _ _ h
    nlinarith
