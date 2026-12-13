-- Prove2me | solution 2 for MagneticBrouwerK43.thm9_finite_k_quantum_separation
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:16:46.973593+00:00
-- url     : https://prove2.me/submissions/bfe42eda-e181-4175-934c-431b1c738298

import Mathlib
theorem solution :
    (4 < 5) ∧
    (48 < 64) ∧
    (36 < 45) ∧
    (25 < 26) ∧
    (21 < 24) ∧
    (231 < 252) ∧
    ((3 * 16 - 2 * 8 + 2 * 4 - 2) / 2 = 19) ∧
    ((3 * 3 * 2 * 7) / 2 = 63) ∧
    ((3 * 5 * 4 * 21) / 2 = 630) ∧
    ((2 : Nat) ^ 7 < 8 ^ 3) := by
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
