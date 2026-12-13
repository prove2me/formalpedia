-- Prove2me | solution 2 for BornRigidity.witness_d3_n5_tail_all_k_ge_99
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:40:28.833966+00:00
-- url     : https://prove2.me/submissions/5eafb2aa-d4ef-4ff2-b39d-49c868a7caca

import Mathlib
import Definitions.hex_94.hex_7d.Def_BornRigidity_8GCTPA

open BornRigidity
theorem solution (k : Nat) (hk : k >= 99) :
    4 * 75361000 * (k + 1) > 45 * 666931953 := by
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
