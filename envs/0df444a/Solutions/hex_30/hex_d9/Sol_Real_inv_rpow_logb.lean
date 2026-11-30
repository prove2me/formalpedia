-- Prove2me | solution 1 for Real.inv_rpow_logb
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-11-28T12:25:58.746468+00:00
-- url     : https://prove2.me/submissions/efcebc09-70ed-4a96-aec8-ce292f9cce74

import Mathlib.Analysis.SpecialFunctions.Log.Base



open Real

set_option autoImplicit false

theorem solution {b : ℝ} (hb : 0 < b) (hb' : b ≠ 1) {x : ℝ} (hx : 0 < x) :
    b⁻¹ ^ Real.logb b x = x⁻¹ := by
  rw [Real.inv_rpow (le_of_lt hb), Real.rpow_logb hb hb' hx]

