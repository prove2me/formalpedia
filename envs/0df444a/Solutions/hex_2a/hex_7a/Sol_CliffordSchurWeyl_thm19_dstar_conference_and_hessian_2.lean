-- Prove2me | solution 2 for CliffordSchurWeyl.thm19_dstar_conference_and_hessian
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:44:27.274577+00:00
-- url     : https://prove2.me/submissions/0e7c7288-2fd5-4c96-a152-baf6d5ab405b

import Mathlib
import Definitions.hex_b0.hex_a9.Def_CliffordSchurWeyl_99ETTD

open CliffordSchurWeyl
theorem solution :
    ((-3) * (-3) + 4 * 4 = 5 * 5) ∧
    (30 * 1 = 6 * 5) ∧
    (4 * 6 - 9 * 5 = -21) ∧
    (-21 * 25 = -7 * 75) ∧
    (243 * 4 < 27 * 40) ∧
    (5 * 4 + 10 * 40 = 420) ∧
    (26 * 225 = 5 * 1125 + 225) := by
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
