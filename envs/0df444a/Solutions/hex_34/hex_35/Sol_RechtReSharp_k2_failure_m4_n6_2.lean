-- Prove2me | solution 2 for RechtReSharp.k2_failure_m4_n6
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:38:35.749165+00:00
-- url     : https://prove2.me/submissions/bac56178-f2a5-4378-a414-f950197dcd94

import Mathlib
import Definitions.hex_fe.hex_0a.Def_RechtReSharpThreshold_9MWAVD

open RechtReSharp
theorem solution :
    (6 : Int) * 6 * (2 - 1) < 4 * (6 - 1) * 2 := by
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
