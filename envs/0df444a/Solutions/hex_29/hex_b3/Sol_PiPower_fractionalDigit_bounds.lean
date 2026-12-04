-- Prove2me | solution 1 for PiPower.fractionalDigit_bounds
-- status  : ACCEPTED   (prove)
-- author  : @Yin-Kai Yu (余荫铠)
-- created : 2026-12-04T08:34:45.506068+00:00
-- url     : https://prove2.me/submissions/337ce001-f797-44b4-bf41-38bdc1283def

import Mathlib
import Definitions.hex_aa.hex_7e.Def_PiPower_DigitChanges
import Definitions.hex_2e.hex_c0.Def_PiBaseB_Approximation

open Filter
open scoped Topology BigOperators
open PiNormality PiPower
theorem solution (x : ℝ) {b : ℕ} (hb : 2 ≤ b) (n : ℕ) :
    0 ≤ fractionalDigit x b n ∧ fractionalDigit x b n < b := by
  unfold fractionalDigit
  have h1 := Int.floor_le ((b : ℝ)^n*x)
  have h2 := Int.lt_floor_add_one ((b : ℝ)^n*x)
  have hb' : (0:ℝ) < b := by positivity
  constructor
  · apply Int.sub_nonneg_of_le
    apply Int.le_floor.mpr
    push_cast
    rw [pow_succ', mul_assoc]
    exact mul_le_mul_of_nonneg_left h1 hb'.le
  · apply sub_lt_iff_lt_add.mpr
    apply Int.floor_lt.mpr
    push_cast
    rw [pow_succ', mul_assoc]
    nlinarith [mul_lt_mul_of_pos_left h2 hb']
