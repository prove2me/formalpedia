-- Prove2me | solution 1 for GlobalRatioMonotonicity.weighted_turan_pos
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T19:32:50.824507+00:00
-- url     : https://prove2.me/submissions/4c01f57f-fb0f-4ad3-8bc1-0cef8bb2c160

import Definitions.hex_ab.hex_10.Def_GlobalRatioMonotonicity_84B8TM
import Theorems.hex_39.hex_94.Thm_GlobalRatioMonotonicity_rat_mul_pos
import Theorems.hex_15.hex_09.Thm_GlobalRatioMonotonicity_weighted_turan_factorization

open GlobalRatioMonotonicity

theorem solution {m u v c : Rat}
    (hm : 1 ≤ m) (hc : 0 < c)
    (hS : 3 * c < u + v) (hP : (2 * m + 1) * c < v - u) :
    0 < deltaExpanded m u v c := by
  rw [weighted_turan_factorization]
  unfold deltaFactored
  have h1 : 0 < 2 * m * (m + 1) := by
    have hm0 : 0 < m := by grind
    have hm1 : 0 < m + 1 := by grind
    exact rat_mul_pos (rat_mul_pos (by grind) hm0) hm1
  have h2 : 0 < ((u + v) - 3 * c) * ((v - u) - (2 * m + 1) * c) :=
    rat_mul_pos (by grind) (by grind)
  have h3 : 0 < (2 * m + 1) * c * c :=
    rat_mul_pos (rat_mul_pos (by grind) hc) hc
  have h4 : 0 < ((u + v) - 3 * c) * ((v - u) - (2 * m + 1) * c) + (2 * m + 1) * c * c := by
    grind
  exact rat_mul_pos h1 h4
