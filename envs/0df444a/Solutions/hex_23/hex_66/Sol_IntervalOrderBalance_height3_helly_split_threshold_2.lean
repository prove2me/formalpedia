-- Prove2me | solution 2 for IntervalOrderBalance.height3_helly_split_threshold
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:43:35.956384+00:00
-- url     : https://prove2.me/submissions/6454d9a2-ccf8-4890-976e-697556c7d326

import Mathlib
import Definitions.hex_99.hex_a6.Def_IntervalOrderBalanceCore_9TT8J0

open IntervalOrderBalance
theorem solution (m tStar s : Nat)
    (ht_lo : 2 ≤ tStar) (_ht_hi : tStar ≤ m - 1) (hm : 4 * s + 4 ≤ m) :
    2 * s + 2 ≤ m - tStar ∨ 2 * s + 2 ≤ tStar - 1 := by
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
