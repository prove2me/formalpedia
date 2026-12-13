-- Prove2me | solution 2 for HodgeBraessCore.simplicial_stage_uniform_lower_bounds
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:45:13.652496+00:00
-- url     : https://prove2.me/submissions/e4cee1cd-4746-4ab4-9f05-9ec84af5b60d

import Mathlib
import Definitions.hex_3e.hex_58.Def_HodgeBraessCore_8YFBTZ

open HodgeBraessCore
theorem solution (I Y A G : Int)
    (hI : Y ≤ 3 * I) (hG : 0 ≤ G) (hY : 0 ≤ Y) :
    -- Cleared by 42: 21*I + 21*A >= 21*A + Y (since 3*I >= Y => 21*I >= 7*Y >= Y)
    21 * A + Y ≤ 21 * I + 21 * A ∧
    -- Cleared by 126: 63*I + 42*(A + G) >= 2*(21*A + G + Y) = 42*A + 2*G + 2*Y
    42 * A + 2 * G + 2 * Y ≤ 63 * I + 42 * (A + G) := by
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
