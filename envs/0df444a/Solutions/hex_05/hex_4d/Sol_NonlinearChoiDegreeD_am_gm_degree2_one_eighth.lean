-- Prove2me | solution 1 for NonlinearChoiDegreeD.am_gm_degree2_one_eighth
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T14:16:05.792177+00:00
-- url     : https://prove2.me/submissions/1c956483-2562-4719-ac44-dc0866ae0572

import Definitions.hex_64.hex_cb.Def_NonlinearChoiDegreeD_88JV9H

open NonlinearChoiDegreeD

theorem solution (a b : Int) (_ha : 0 ≤ a) (_hb : 0 ≤ b) :
    8 * b * (a - b) ≤ (a + b) * (a + b) := by
  have hsq : 0 ≤ (a - 3 * b) * (a - 3 * b) := by
    by_cases h : 0 ≤ a - 3 * b
    · exact Int.mul_nonneg h h
    · have h' : 0 ≤ -(a - 3 * b) := by omega
      have hm : 0 ≤ (-(a - 3 * b)) * (-(a - 3 * b)) := Int.mul_nonneg h' h'
      grind
  grind
