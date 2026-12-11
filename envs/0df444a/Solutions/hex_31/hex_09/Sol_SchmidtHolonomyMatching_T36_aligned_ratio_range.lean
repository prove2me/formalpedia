-- Prove2me | solution 1 for SchmidtHolonomyMatching.T36_aligned_ratio_range
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T07:33:29.991612+00:00
-- url     : https://prove2.me/submissions/910767af-2d09-4052-bf54-a76d978c20a6

import Mathlib
theorem solution (p q d : Int)
    (_hd : 2 ≤ d) (_hq : 0 < q) (hlo : q ≤ d * p) (hhi : p ≤ q) :
    d * (2 * q - p) ≤ (2 * d - 1) * q ∧ (2 * q - p) ≥ q := by
  constructor
  · nlinarith
  · linarith
