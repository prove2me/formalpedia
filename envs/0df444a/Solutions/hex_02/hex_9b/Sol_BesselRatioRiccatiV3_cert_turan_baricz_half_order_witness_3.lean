-- Prove2me | solution 3 for BesselRatioRiccatiV3.cert_turan_baricz_half_order_witness
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:16:59.30354+00:00
-- url     : https://prove2.me/submissions/2fda9c05-ca52-449e-863b-76b3a8e44d95

import Mathlib
theorem solution :
    -- nu = 1/2: 2*nu + 1 = 2, x = 2, r = 1/2:
    -- r' = 1 - (2/2)*(1/2) - 1/4 = 1/4 > 0;
    -- Turan deficit = 1 - (1/2)*(1/2) - 1/4 = 1/2 = r' + r/x = 1/4 + 1/4 > 1/4!
    let derivNum : Int := 2 * 2 * 2 * 2 - (2 * 1 + 2) * 1 * 1 * 2 - 2 * 2 * 1 * 1 -- 16 - 8 - 4 = 4
    let turanNum : Int := 2 * 2 * 2 * 2 - 2 * 1 * 1 * 1 * 2 - 2 * 2 * 1 * 1       -- 16 - 4 - 4 = 8
    derivNum = 4 ∧ turanNum = 8 ∧ turanNum = derivNum + 2 * 1 * 1 * 2 := by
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
