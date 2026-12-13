-- Prove2me | solution 2 for QuantumThermomajorization.catalytic_sharpness_benchmark_R5_C_half
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:16:46.983335+00:00
-- url     : https://prove2.me/submissions/9f0ddfbc-be82-4ad3-902b-8be11ba59a32

import Mathlib
theorem solution :
    -- (5 - 1/2) / (1 + (1/2)*(5 - 2)) = (9/2) / (5/2) = 9/5:
    (2 * 5 - 1) * 5 = 9 * (2 + 3) ∧
    -- At lam = 4: (lam/C_* + 1)/(lam + 1) = (8 + 1)/5 = 9/5 and (lam + R)/(lam + 1) = 9/5:
    (4 * 2 + 1) = 9 ∧ (4 + 5) = 9 ∧ (4 + 1) = 5 := by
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
