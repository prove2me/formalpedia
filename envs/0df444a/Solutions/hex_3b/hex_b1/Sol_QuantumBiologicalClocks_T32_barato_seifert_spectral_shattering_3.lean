-- Prove2me | solution 3 for QuantumBiologicalClocks.T32_barato_seifert_spectral_shattering
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:14:42.662098+00:00
-- url     : https://prove2.me/submissions/9b2f546a-6056-4002-891c-d024b79be466

import Mathlib
theorem solution :
    (64 * 1 * 1 - (1 - 0) * (1 - 0)) * 3 > (3 * 1 + 0) * (3 * 1 + 0) * 1 := by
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
