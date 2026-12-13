-- Prove2me | solution 2 for KPathInertiaSylvesterCore.thm4_finite_exact_certificates
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:16:59.453492+00:00
-- url     : https://prove2.me/submissions/b66d19cd-9c11-4dba-b96e-1478871e7cc7

import Mathlib
theorem solution :
    -- Exact det(T_{k+2}) = 7 - k and det(B_{k+2}) = k - 8 at boundary k = 7, 8, 9:
    ((7 : Int) - 7 = 0 ∧ (7 : Int) - 8 = -1 ∧ (7 : Int) - 9 = -2 ∧
     (7 : Int) - 8 = -1 ∧ (8 : Int) - 8 = 0 ∧ (9 : Int) - 8 = 1) ∧
    -- Exact periodic negative-inertia increments for k = 2..10:
    (2 * 0 / 4 = 0 ∧ 2 * 2 / 2 = 2 ∧ 4 * 2 / 4 = 2 ∧ 4 * 4 / 2 = 8 ∧
     6 * 4 / 4 = 6 ∧ 6 * 6 / 2 = 18 ∧ 8 * 6 / 4 = 12 ∧ 8 * 8 / 2 = 32 ∧ 10 * 8 / 4 = 20) := by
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
