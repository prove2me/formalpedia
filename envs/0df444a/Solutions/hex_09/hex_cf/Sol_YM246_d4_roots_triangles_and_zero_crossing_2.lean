-- Prove2me | solution 2 for YM246.d4_roots_triangles_and_zero_crossing
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:18:25.722277+00:00
-- url     : https://prove2.me/submissions/5836851b-3321-4ac1-b3c9-e93d0fed33d7

import Mathlib
import Definitions.hex_e6.hex_6a.Def_Core_9DATBP

open YM246
theorem solution :
    d4Roots.length = 24 ∧
    d4PosRoots.length = 12 ∧
    allL (fun r => intEq (vec4Dot r r) 2 && intEq (vec4Sum r % 2) 0) d4Roots = true ∧
    originTriangles.length = 96 ∧
    countL triCrossesSiteH0 originTriangles = 0 ∧
    countL triCrossesDiag01 originTriangles = 8 := by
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
