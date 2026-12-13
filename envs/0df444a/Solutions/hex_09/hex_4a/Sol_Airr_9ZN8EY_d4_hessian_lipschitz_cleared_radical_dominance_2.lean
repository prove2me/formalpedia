-- Prove2me | solution 2 for Airr_9ZN8EY.d4_hessian_lipschitz_cleared_radical_dominance
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:16:59.294975+00:00
-- url     : https://prove2.me/submissions/d2d93b6a-c074-4178-861c-80c2dfdf2a2e

import Mathlib
theorem solution :
    -- Compare raw D4: 8 * (15 + 2*sqrt(33)) = 120 + 16*sqrt(33)
    -- against raw Z4: 6 * (28 + 8*sqrt(5)) = 168 + 48*sqrt(5)
    -- Strict rational upper/lower bridges: 16*sqrt(33) < 92 (since 256*33 = 8448 < 8464 = 92^2)
    -- and 48*sqrt(5) > 107 (since 2304*5 = 11520 > 11449 = 107^2),
    -- so 8*C0(3) < 120 + 92 = 212 < 275 = 168 + 107 < 6*C0(4)!
    (256 * 33 < 92 * 92) ∧ (107 * 107 < 2304 * 5) ∧ (120 + 92 < 168 + 107) := by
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
