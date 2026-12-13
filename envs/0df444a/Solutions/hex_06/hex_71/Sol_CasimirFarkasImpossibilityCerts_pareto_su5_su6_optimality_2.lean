-- Prove2me | solution 2 for CasimirFarkasImpossibilityCerts.pareto_su5_su6_optimality
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:16:39.955489+00:00
-- url     : https://prove2.me/submissions/6dc2ec4e-1d95-45c5-8edb-335298c4f703

import Mathlib
theorem solution :
    (Nat.blt (6 * 6 * 5) (25 * 25) = true) ∧
    (Nat.blt (6 * 6) (5 * 5 * 5) = true) ∧
    (27 * 1 - 2 * 1 = 25) ∧
    (28 - 3 = 25) ∧
    (81 - 56 = 25) ∧
    (Nat.blt 25 (2 * 16) = true) := by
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
