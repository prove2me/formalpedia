-- Prove2me | solution 3 for QuantumEnzymeCatalysis.T03_classical_km1_1_witness
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:16:08.816606+00:00
-- url     : https://prove2.me/submissions/9463fb26-cc91-4d8c-9a4e-794ce17583ae

import Mathlib
theorem solution :
    ((1 + 4 + 2 + 2) * (1 + 4 + 2 + 2) = 81) ∧ (2 * 4 * (1 + 2 + 2 + 1) = 48) ∧
    (81 - 48 = 33) ∧ (33 * 27 = 11 * 81) ∧ (11 * 2 < 27) := by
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
