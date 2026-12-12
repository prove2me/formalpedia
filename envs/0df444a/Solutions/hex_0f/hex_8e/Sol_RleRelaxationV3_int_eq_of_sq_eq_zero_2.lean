-- Prove2me | solution 2 for RleRelaxationV3.int_eq_of_sq_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T07:02:19.041401+00:00
-- url     : https://prove2.me/submissions/8e6c5503-bc0f-48ad-b95b-7161a4aee3d7

import Definitions.hex_82.hex_4e.Def_RleRelaxationV3_8MRSX3
import Theorems.hex_ef.hex_c8.Thm_RleRelaxationV3_int_mul_pos

open RleRelaxationV3

theorem solution (a b : Int) (h : (a - b) * (a - b) = 0) : a = b := by
  by_cases hne : a = b
  · exact hne
  · by_cases hgt : 0 < a - b
    · have := int_mul_pos hgt hgt; omega
    · have hlt : 0 < -(a - b) := by omega
      have hp := int_mul_pos hlt hlt
      have he : (-(a - b)) * (-(a - b)) = (a - b) * (a - b) := by grind
      omega
