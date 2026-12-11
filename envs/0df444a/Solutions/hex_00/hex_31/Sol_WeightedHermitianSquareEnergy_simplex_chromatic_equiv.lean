-- Prove2me | solution 1 for WeightedHermitianSquareEnergy.simplex_chromatic_equiv
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T01:51:26.701036+00:00
-- url     : https://prove2.me/submissions/e919f919-bff4-49c1-a33c-afb9d151d3cb

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

theorem solution (c s_min s_max : Int) :
    (c * s_min >= s_min + s_max) ↔ ((c - 1) * s_min >= s_max) := by
  constructor <;> intro h <;> nlinarith
