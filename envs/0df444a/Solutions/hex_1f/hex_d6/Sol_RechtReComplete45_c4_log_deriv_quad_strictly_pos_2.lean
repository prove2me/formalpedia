-- Prove2me | solution 2 for RechtReComplete45.c4_log_deriv_quad_strictly_pos
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T23:27:52.35212+00:00
-- url     : https://prove2.me/submissions/b5bec699-3ea1-471b-94c1-cf249ebbf896

import Definitions.hex_c9.hex_52.Def_RechtReComplete45_9EP97Z
import Theorems.hex_c2.hex_46.Thm_RechtReComplete45_c4_log_deriv_quad_pos

open RechtReComplete45

theorem solution (n : Int) : 3 * n * n - 8 * n + 6 > 0 := by
  have hsq : (3 * n - 4) * (3 * n - 4) ≥ 0 := by
    by_cases h : 3 * n - 4 ≥ 0
    · exact Int.mul_nonneg h h
    · have h2 : -(3 * n - 4) ≥ 0 := by omega
      have h3 : (-(3 * n - 4)) * (-(3 * n - 4)) ≥ 0 := Int.mul_nonneg h2 h2
      have h4 : (-(3 * n - 4)) * (-(3 * n - 4)) = (3 * n - 4) * (3 * n - 4) := by grind
      omega
  have hid := c4_log_deriv_quad_pos n
  omega
