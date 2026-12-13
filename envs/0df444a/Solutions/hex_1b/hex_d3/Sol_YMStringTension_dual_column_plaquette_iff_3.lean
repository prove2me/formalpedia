-- Prove2me | solution 3 for YMStringTension.dual_column_plaquette_iff
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:41:59.923892+00:00
-- url     : https://prove2.me/submissions/131360a3-9d05-46c3-8eb3-1fae45d48059

import Mathlib
import Definitions.hex_31.hex_3c.Def_StringTensionCerts_903B6R

open YMStringTension
theorem solution (i j x1 x2 : Nat) :
    ((x1 = i ∧ x2 <= j) ↔ ¬ (x1 = i ∧ x2 + 1 <= j)) ↔ (x1 = i ∧ x2 = j) := by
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
