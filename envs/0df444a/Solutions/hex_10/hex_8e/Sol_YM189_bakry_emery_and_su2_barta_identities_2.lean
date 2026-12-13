-- Prove2me | solution 2 for YM189.bakry_emery_and_su2_barta_identities
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:16:59.689245+00:00
-- url     : https://prove2.me/submissions/a68953ac-59a5-49ba-9904-e91338674b32

import Mathlib
theorem solution (r : Nat) :
    -- Bakry-Emery denominators: 18 + 38 = 56, 2 * 56 = 112; SU(2): 4/112 = 1/28
    (18 + 38 = 56) ∧
    (2 * 56 = 112) ∧
    (4 * 28 = 112) ∧
    -- Exact Barta-Darboux cleared coefficients (m=0: 2*5 - 2^2 = 6 = 2*3; m=1: 1*5 - 1^2 = 4 = 2*2)
    (2 * 5 - 2 * 2 = 2 * 3) ∧
    (1 * 5 - 1 * 1 = 2 * 2) ∧
    -- Universal spectral gap >= 3/2 (cleared by 50): 75 <= 75 + 6*r^2 and 75 <= 75 + 4*r^2
    (75 ≤ 75 + 6 * (r * r)) ∧
    (75 ≤ 75 + 4 * (r * r)) := by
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
