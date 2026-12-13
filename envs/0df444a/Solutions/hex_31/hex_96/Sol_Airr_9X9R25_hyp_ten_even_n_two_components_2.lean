-- Prove2me | solution 2 for Airr_9X9R25.hyp_ten_even_n_two_components
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:16:46.607026+00:00
-- url     : https://prove2.me/submissions/480c03de-68e2-4bee-aaed-00478dffac7e

import Mathlib
theorem solution (w1 w2 i1 i2 n : Nat)
    (heven : n % 2 = 0)
    (hw : w2 = w1 + 1 ∨ w1 = w2 + 1)
    (hi : (i2 = i1 + 1 ∧ i1 + 1 < n) ∨ (i1 = i2 + 1 ∧ i2 + 1 < n) ∨ (i1 = 0 ∧ i2 + 1 = n) ∨ (i2 = 0 ∧ i1 + 1 = n)) :
    (w1 + i1) % 2 = (w2 + i2) % 2 := by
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
