-- Prove2me | solution 1 for Kyprianou.Ch05.creepingRootSeparationV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T15:53:54.819863+00:00
-- url     : https://prove2.me/submissions/4a5821fa-e69d-48f5-b6ef-e8c2c2be6dc0

import Mathlib.Analysis.Real.Sqrt
import Mathlib.MeasureTheory.SetSemiring
open MeasureTheory Set Filter
open scoped ENNReal NNReal
set_option autoImplicit false
/-- A point strictly between the roots makes the product positive, contradicting the quadratic inequality. -/
theorem solution (a c : ℝ) (hc : 3 / 4 < c)
    (h : a * (1 - a) ≤ 1 - c) :
    a ≤ 1 / 2 - Real.sqrt (c - 3 / 4) ∨
    1 / 2 + Real.sqrt (c - 3 / 4) ≤ a := by
  by_contra hn
  push_neg at hn
  have hs := Real.sq_sqrt (show 0 ≤ c - 3 / 4 by linarith)
  have hp : 0 <
      (a - 1 / 2 + Real.sqrt (c - 3 / 4)) *
      (1 / 2 + Real.sqrt (c - 3 / 4) - a) :=
    mul_pos (by linarith [hn.1]) (by linarith [hn.2])
  nlinarith

