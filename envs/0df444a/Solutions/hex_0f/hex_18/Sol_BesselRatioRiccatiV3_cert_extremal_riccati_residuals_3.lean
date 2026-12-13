-- Prove2me | solution 3 for BesselRatioRiccatiV3.cert_extremal_riccati_residuals
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:16:59.356034+00:00
-- url     : https://prove2.me/submissions/e9cc58e7-1cc4-43a9-8487-6609d0da1199

import Mathlib
theorem solution :
    -- nu = 1/2 (n=1, q=2): 2n+q = 4, 2n+3q = 8, 4*q^2*(2n+q)*(2n+3q) = 16*4*8 = 512 > 0
    (4 * (2 : Int) * 2 * (2 * 1 + 2) * (2 * 1 + 3 * 2) = 512) ∧
    -- Strict AM-GM gap (2n+2q)^2 - (2n+q)*(2n+3q) = q^2 at nu=0, 1/2, 5/2:
    ((2 * 0 + 2 * 1) ^ 2 - (2 * 0 + 1) * (2 * 0 + 3) = (1 : Int) ^ 2) ∧
    ((2 * 1 + 2 * 2) ^ 2 - (2 * 1 + 2) * (2 * 1 + 6) = (2 : Int) ^ 2) ∧
    ((2 * 5 + 2 * 2) ^ 2 - (2 * 5 + 2) * (2 * 5 + 6) = (2 : Int) ^ 2) := by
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
