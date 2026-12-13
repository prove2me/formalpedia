-- Prove2me | solution 3 for QuantumEnzymeCatalysis.T24_bursting_silencing_witness_s12
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:14:50.91948+00:00
-- url     : https://prove2.me/submissions/af863f6d-8f7a-400b-87c1-d7cd3e6b4394

import Mathlib
theorem solution :
    (21313 > 21025) ∧ (12 * (4 * 4) + 2 * (4 + 2 + 4) = 212) ∧ (4 * 12 * 212 = 10176) := by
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
