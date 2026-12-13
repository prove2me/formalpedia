-- Prove2me | solution 3 for ForgottenOrderV2.twoblock_counterexample_series
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:46:14.495558+00:00
-- url     : https://prove2.me/submissions/851bfaa2-e83d-4f5d-afdb-893a00fb6d9d

import Mathlib
import Definitions.hex_fe.hex_76.Def_ForgottenOrderV2_9T4RBD

open ForgottenOrderV2
theorem solution (a2_num : Int) :
    -- If p = w^2 - (a2/3) y^2 w^2 - (1/3) w^4, then in 2p(1-p):
    -- coeff of w^2 is 2; coeff of y^2 w^2 is -2 * (a2/3); coeff of w^4 is -2/3 - 2 = -8/3.
    -- Diamond norm of remainder R_y^(beta) has leading y^2 w^2 coeff 2 * (2 a2 / 3) = 4 a2 / 3.
    (2 * (2 * a2_num) = 4 * a2_num) ∧
    -- Specific cases:
    -- Case 1: a = 1/2 (a2 = 1/4) => 4 * (1/4) / 3 = 1/3
    (4 * 1 = 1 * 4) ∧
    -- Case 2: a = 1 (a2 = 1) => 4 * 1 / 3 = 4/3
    (4 * 1 = 4) := by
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
