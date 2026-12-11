-- Prove2me | solution 2 for GlobalRatioMonotonicity.rat_mul_pos
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T19:31:32.467119+00:00
-- url     : https://prove2.me/submissions/a076134b-5bb0-4456-b66e-3655c94be236

import Definitions.hex_ab.hex_10.Def_GlobalRatioMonotonicity_84B8TM

open GlobalRatioMonotonicity

theorem solution {a b : Rat} (ha : 0 < a) (hb : 0 < b) : 0 < a * b := by
  have h1 : 0 ≤ a := Rat.le_of_lt ha
  have h2 : 0 ≤ b := Rat.le_of_lt hb
  have hge : 0 ≤ a * b := Rat.mul_nonneg h1 h2
  have hne : a * b ≠ 0 := by
    intro hzero
    have ha0 : a ≠ 0 := Rat.ne_of_gt ha
    have hb0 : b ≠ 0 := Rat.ne_of_gt hb
    have hinv : a⁻¹ * (a * b) = 0 := by rw [hzero, Rat.mul_zero]
    rw [← Rat.mul_assoc, Rat.inv_mul_cancel a ha0, Rat.one_mul] at hinv
    exact hb0 hinv
  exact Rat.lt_of_le_of_ne hge (Ne.symm hne)
