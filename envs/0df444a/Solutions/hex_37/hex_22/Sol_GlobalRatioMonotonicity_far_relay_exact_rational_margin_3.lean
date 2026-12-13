-- Prove2me | solution 3 for GlobalRatioMonotonicity.far_relay_exact_rational_margin
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:44:28.268482+00:00
-- url     : https://prove2.me/submissions/89522318-194e-46af-9091-93a6beefcf10

import Mathlib
import Definitions.hex_ab.hex_10.Def_GlobalRatioMonotonicity_84B8TM

open GlobalRatioMonotonicity
theorem solution :
    let d1dHi : Rat := 1 + (1 : Rat) / 1000000000000000
    (899 / 1000 : Rat) <
      (19 / 20 : Rat) - d1dHi * ((1 / 20 : Rat) + (1 : Rat) / 1000000000000000000000000000000) -
        (1 / 100000 : Rat) := by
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
