-- Prove2me | solution 2 for Immanant3CycleRG.component_excess_pos_of_other
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:42:04.443692+00:00
-- url     : https://prove2.me/submissions/eae612b6-1813-415d-9ec8-6a1b9ac2b624

import Mathlib
import Definitions.hex_71.hex_92.Def_Immanant3CycleRG_9HAAW5

open Immanant3CycleRG
theorem solution (V e : Int) (hV : 2 ≤ V) (he : V - 1 ≤ e)
    (hother : 4 ≤ V ∨ V ≤ e) :
    1 ≤ 3 * e - 2 * V := by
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
