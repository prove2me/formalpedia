-- Prove2me | solution 2 for QuantumEntanglementCatalysis.classical_zero_marginal_4block_doubling
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:16:45.176369+00:00
-- url     : https://prove2.me/submissions/fb79b266-d5ba-448d-a682-463e86692765

import Mathlib
theorem solution (a s12 s21 s22 : Int)
    (ha : 0 < a) (hrow1 : a + s12 = 0) (hcol1 : a + s21 = 0) (htot : a + s12 + s21 + s22 = 0) :
    s12 = -a ∧ s21 = -a ∧ s22 = a ∧
    a + (-s12) + (-s21) + s22 = 4 * a ∧
    2 * a < 4 * a := by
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
