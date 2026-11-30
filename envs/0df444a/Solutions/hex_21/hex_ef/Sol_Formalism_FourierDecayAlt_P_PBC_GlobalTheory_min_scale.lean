-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PBC.GlobalTheory.min_scale
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-11-29T17:25:44.972785+00:00
-- url     : https://prove2.me/submissions/972e44e4-a0db-42d1-b3ba-9f025bfaed1b

import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity


set_option autoImplicit false

theorem solution (c y : ℝ) (hc : 1 ≤ c) (_hy : 0 ≤ y) : min 1 (c * y) ≤ c * min 1 y := by
  by_cases h : y ≤ 1
  · rw [min_eq_right h]
    exact min_le_right 1 (c * y)
  · have hy_ge : 1 ≤ y := le_of_lt (lt_of_not_ge h)
    calc
      min 1 (c * y) ≤ 1 := min_le_left 1 (c * y)
      _ ≤ c := hc
      _ = c * min 1 y := by
        rw [min_eq_left hy_ge]
        ring
