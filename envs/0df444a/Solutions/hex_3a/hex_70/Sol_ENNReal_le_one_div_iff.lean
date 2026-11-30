-- Prove2me | solution 1 for ENNReal.le_one_div_iff
-- status  : ACCEPTED   (prove)
-- author  : @ducloc
-- created : 2026-11-28T17:38:36.547199+00:00
-- url     : https://prove2.me/submissions/88ed7ca6-16cc-4aa0-9359-338f213e3876

import Mathlib.Analysis.SpecialFunctions.Pow.NNReal


public section

open ENNReal

open ENNReal

theorem solution {x y : ℝ≥0∞} : x ≤ 1 / y ↔ y ≤ 1 / x := by
  simpa only [one_div] using ENNReal.le_inv_iff_le_inv (a := x) (b := y)
