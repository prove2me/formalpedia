-- Prove2me | solution 2 for HunterOddResolution.odd_n_cubic_root_brackets_n3_to_n11
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:16:54.013601+00:00
-- url     : https://prove2.me/submissions/d88a1c37-9405-4258-aa82-f97950a340e6

import Mathlib
theorem solution :
    let P (r p q : Int) : Int :=
      r * (r + 1) * p^3 + 3 * (r + 1) * p^2 * q + 6 * r * p * q^2 - 6 * q^3
    P 1 58740 100000 < 0 ∧ P 1 58741 100000 > 0 ∧
    P 2 37113 100000 < 0 ∧ P 2 37114 100000 > 0 ∧
    P 3 27106 100000 < 0 ∧ P 3 27107 100000 > 0 ∧
    P 4 21342 100000 < 0 ∧ P 4 21343 100000 > 0 ∧
    P 5 17597 100000 < 0 ∧ P 5 17598 100000 > 0 := by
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
