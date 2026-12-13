-- Prove2me | solution 3 for CriticalSparseQ2.lemma_2_2_double_star_arith
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:44:07.671367+00:00
-- url     : https://prove2.me/submissions/b9647699-9e94-4043-9e06-61e37c0ffe23

import Mathlib
import Definitions.hex_46.hex_96.Def_CriticalSparseQ2Core_8PXTTR

open CriticalSparseQ2
theorem solution (n c_union c_both e_out : Nat)
    (hn : 4 ≤ n)
    (hunion : n - 3 ≤ c_union)
    (hcount : 1 + c_union + c_both + e_out ≤ n - 2) :
    c_union = n - 3 ∧ c_both = 0 ∧ e_out = 0 := by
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
