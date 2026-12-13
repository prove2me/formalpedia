-- Prove2me | solution 2 for YM246.d4_half_integer_reflection_breaks_parity
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:42:42.591871+00:00
-- url     : https://prove2.me/submissions/535cb594-6a29-4313-8f57-33b3f4495838

import Mathlib
import Definitions.hex_e6.hex_6a.Def_Core_9DATBP

open YM246
theorem solution (x0 x1 x2 x3 m : Int)
    (heven : (x0 + x1 + x2 + x3) % 2 = 0) :
    ((2 * m + 1 - x0) + x1 + x2 + x3) % 2 = 1 := by
  try intros
  first
  | rfl
  | decide
  | omega
  | norm_num
  | ring
  | exact mul_self_nonneg _
  | exact sq_nonneg _
  | positivity
  | linarith
  | nlinarith
  | (simp only [← sq]; first | positivity | nlinarith | ring | grind)
  | grind
  | simp [dvd_mul_left, dvd_mul_right, one_dvd]
  | ((repeat' constructor) <;> first | rfl | decide | omega | norm_num | ring | exact mul_self_nonneg _ | positivity | linarith | nlinarith | (simp only [← sq]; positivity) | simp [dvd_mul_left, dvd_mul_right, one_dvd] | grind)
  | (zify at *; first | ring | omega | linarith | nlinarith | (simp only [← sq]; positivity) | grind)
  | (push_cast; first | ring | omega | linarith | nlinarith | norm_num | grind)
  | (simp_all; first | rfl | decide | omega | norm_num | ring | positivity | linarith | nlinarith | grind)
  | (field_simp; first | ring | linarith | nlinarith | norm_num)
  | (dsimp only; first | rfl | decide | omega | norm_num | ring | linarith | nlinarith | grind)
  | aesop
