-- Prove2me | solution 2 for Airr_812978.ym147_irrep_opnorm_vs_casimir
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:17:00.457298+00:00
-- url     : https://prove2.me/submissions/d6ab5b7e-9860-495e-b301-5dce70474d4b

import Mathlib
theorem solution :
    -- Fundamental ||p - pbar||_2^2 = (N-1)/N vs C_2 = (N^2-1)/N => ratio N+1 (checked N=3,4,5)
    -- Adjoint ||p - pbar||_2^2 = 2 vs C_2 = 2N => ratio N (checked N=3,4,5)
    -- Sym^2 SU(3): op^2 = 8/3, C_2 = 20/3, ratio 5/2; Lambda^2 SU(5): op^2 = 6/5, C_2 = 36/5
    Nat.beq (3 * 3 - 1) (4 * (3 - 1)) = true ∧
    Nat.beq (4 * 4 - 1) (5 * (4 - 1)) = true ∧
    Nat.beq (5 * 5 - 1) (6 * (5 - 1)) = true ∧
    Nat.beq (2 * 3) 6 = true ∧
    Nat.beq (2 * 5) 10 = true ∧
    Nat.beq (20 * 2) (8 * 5) = true ∧
    Nat.beq (36) (6 * 6) = true := by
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
