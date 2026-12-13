-- Prove2me | solution 2 for BornRigidity.witness_d3_n5_frame_validity
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:18:26.127508+00:00
-- url     : https://prove2.me/submissions/d9b6fb56-57b6-4896-88b0-2863448f0d50

import Mathlib
import Definitions.hex_94.hex_7d.Def_BornRigidity_8GCTPA

open BornRigidity
theorem solution :
    witnessVecs.all (fun v => dot3 v v == 14) = true ∧
    witnessVecs.foldl (fun acc v => (acc.1 + v.1, acc.2.1 + v.2.1, acc.2.2 + v.2.2)) (0, 0, 0) == (0, 0, 0) ∧
    witnessPairDots.all (fun u => decide (u < 14)) = true ∧
    witnessPairDots.foldl (· + ·) 0 == -35 ∧
    witnessCTail == qNorm 666931953 75361000 := by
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
