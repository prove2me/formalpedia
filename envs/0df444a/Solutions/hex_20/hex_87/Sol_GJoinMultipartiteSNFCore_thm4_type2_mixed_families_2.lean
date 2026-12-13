-- Prove2me | solution 2 for GJoinMultipartiteSNFCore.thm4_type2_mixed_families
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:42:32.567955+00:00
-- url     : https://prove2.me/submissions/218e4f45-6bef-47e6-b758-ad5b77f017e1

import Mathlib
import Definitions.hex_ff.hex_db.Def_GJoinMultipartiteSNFCore_89ARFK

open GJoinMultipartiteSNFCore
theorem solution (a b : Nat) :
    let q := 1 + 3 * a + 2 * b
    (q - 1 : Int) * 2 - (6 * (a : Int) + 4 * (b : Int)) = 0 := by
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
