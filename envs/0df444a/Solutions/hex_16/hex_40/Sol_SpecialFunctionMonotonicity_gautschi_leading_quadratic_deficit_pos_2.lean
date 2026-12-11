-- Prove2me | solution 2 for SpecialFunctionMonotonicity.gautschi_leading_quadratic_deficit_pos
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T22:00:39.356733+00:00
-- url     : https://prove2.me/submissions/54b58670-fbb4-46ed-8089-aa0199eb13c2

import Definitions.hex_b0.hex_4f.Def_SpecialFunctionMonotonicity_9W4B2K

open SpecialFunctionMonotonicity

theorem solution (p d : Int) (hp : 0 < p) (hpd : p < d) :
    0 < p * (d - p) * (2 * d - p) ∧
    p * (d - p) * (2 * d - p) < 2 * d ^ 3 := by
  have h1 : 0 < d - p := by omega
  have h2 : 0 < 2 * d - p := by omega
  have hpos : 0 < p * (d - p) * (2 * d - p) := Int.mul_pos (Int.mul_pos hp h1) h2
  have hlt1 : p * (d - p) < d * d := by
    have : d * d - p * (d - p) = (d - p) * (d - p) + p * d := by grind
    have ha : 0 < (d - p) * (d - p) := Int.mul_pos h1 h1
    have hb : 0 < p * d := Int.mul_pos hp (by omega)
    omega
  have hlt2 : p * (d - p) * (2 * d - p) < d * d * (2 * d) := by
    have hmul1 : p * (d - p) * (2 * d - p) < (d * d) * (2 * d - p) :=
      Int.mul_lt_mul_of_pos_right hlt1 h2
    have hd2 : 0 < d * d := Int.mul_pos (by omega) (by omega)
    have hmul2 : (d * d) * (2 * d - p) < (d * d) * (2 * d) :=
      Int.mul_lt_mul_of_pos_left (by omega) hd2
    omega
  have hcube : d * d * (2 * d) = 2 * d ^ 3 := by grind
  omega
