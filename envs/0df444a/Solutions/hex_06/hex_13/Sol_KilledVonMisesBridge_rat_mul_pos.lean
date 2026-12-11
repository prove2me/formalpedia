-- Prove2me | solution 1 for KilledVonMisesBridge.rat_mul_pos
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T12:05:19.762274+00:00
-- url     : https://prove2.me/submissions/2f8e8217-1684-49cd-a7ac-410ae8798d1b

import Definitions.hex_b1.hex_2a.Def_KilledVonMisesBridge_9M3T9S

open KilledVonMisesBridge

theorem solution {a b : Rat} (ha : 0 < a) (hb : 0 < b) : 0 < a * b := by
  have ha0 : 0 ≤ a := Rat.le_of_lt ha
  have hb0 : 0 ≤ b := Rat.le_of_lt hb
  have hnn : 0 ≤ a * b := Rat.mul_nonneg ha0 hb0
  have hne : a * b ≠ 0 := by
    intro h
    rcases Rat.mul_eq_zero.mp h with h1 | h2
    · exact Rat.ne_of_gt ha h1
    · exact Rat.ne_of_gt hb h2
  exact Rat.lt_of_le_of_ne hnn (Ne.symm hne)
