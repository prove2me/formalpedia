-- Prove2me | solution 3 for GlobalRatioMonotonicity.rest_block_monotonicity_rates
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:44:40.199509+00:00
-- url     : https://prove2.me/submissions/07279c58-ad76-41b1-9208-71f78aaea5b1

import Mathlib
import Definitions.hex_ab.hex_10.Def_GlobalRatioMonotonicity_84B8TM

open GlobalRatioMonotonicity
theorem solution :
    let beta0 : Rat := 1000 / 9
    let c0 : Rat := 7 / 10
    let v0 : Rat := 159 / 500
    c0 * c0 < 1 / 2 ∧
    (11 / 2 : Rat) / beta0 < 2 * c0 * v0 ∧
    (1 / 10 : Rat) < 1 / 9 ∧
    (7 : Rat) / beta0 < (8 / 3 : Rat) * c0 := by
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
