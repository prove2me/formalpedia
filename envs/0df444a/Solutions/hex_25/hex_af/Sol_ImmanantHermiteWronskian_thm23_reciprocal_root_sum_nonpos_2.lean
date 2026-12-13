-- Prove2me | solution 2 for ImmanantHermiteWronskian.thm23_reciprocal_root_sum_nonpos
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:41:28.145262+00:00
-- url     : https://prove2.me/submissions/6cb15c50-23dc-492d-9080-3a8aaaff49fd

import Mathlib
import Definitions.hex_2c.hex_71.Def_ImmanantHermiteWronskian_8279GG

open ImmanantHermiteWronskian
theorem solution (a0 b0 r : Nat) (hba : a0 ≤ b0) :
    (a0 : Int) - (b0 : Int) ≤ 0 ∧ 0 < 2 * r + 1 := by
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
