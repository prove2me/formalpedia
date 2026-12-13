-- Prove2me | solution 3 for YMStringTension.interior_links_le_two_area
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:40:16.304248+00:00
-- url     : https://prove2.me/submissions/fb980905-518c-4bec-82ac-69a652d93c78

import Mathlib
import Definitions.hex_31.hex_3c.Def_StringTensionCerts_903B6R

open YMStringTension
theorem solution (eInt area : Nat) (h : 2 * eInt <= 4 * area) :
    eInt <= 2 * area := by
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
