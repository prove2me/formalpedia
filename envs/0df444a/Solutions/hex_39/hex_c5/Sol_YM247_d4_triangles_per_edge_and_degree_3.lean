-- Prove2me | solution 3 for YM247.d4_triangles_per_edge_and_degree
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:18:03.922688+00:00
-- url     : https://prove2.me/submissions/267a7c49-c906-40ac-8a77-769355fd347d

import Mathlib
import Definitions.hex_1e.hex_08.Def_Core_8FR9F1

set_option maxRecDepth 200000
open YM247
theorem solution :
    myAll (fun r => Nat.beq (myLength (myFilter (fun s => intEq (dot4 r s) 1) d4Roots)) 8) d4Roots = true ∧
    3 * (8 - 1) = 21 ∧ 4 * (6 - 1) = 20 := by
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
