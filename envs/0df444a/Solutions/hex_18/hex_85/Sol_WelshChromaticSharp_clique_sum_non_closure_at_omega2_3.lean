-- Prove2me | solution 3 for WelshChromaticSharp.clique_sum_non_closure_at_omega2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:18:25.03303+00:00
-- url     : https://prove2.me/submissions/1a9a45c3-66ff-4411-b4bd-5421f5a0f3c6

import Mathlib
import Definitions.hex_66.hex_96.Def_WelshChromaticSharp_9F4V5T

open WelshChromaticSharp
theorem solution :
    selfCliqueSumFail10 pC5_10 0 21 = true ∧
    selfCliqueSumFail10 pC5_10 1 21 = true ∧
    selfCliqueSumFail10 pC5_10 2 21 = true ∧
    selfCliqueSumFail10 pK23_10 2 21 = true ∧
    selfCliqueSumFail10 pK34_10 2 21 = true := by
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
