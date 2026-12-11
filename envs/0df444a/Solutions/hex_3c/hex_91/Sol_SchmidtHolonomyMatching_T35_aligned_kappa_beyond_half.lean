-- Prove2me | solution 1 for SchmidtHolonomyMatching.T35_aligned_kappa_beyond_half
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T07:33:30.786908+00:00
-- url     : https://prove2.me/submissions/10c2ffa0-ef41-422e-a0c5-022bd3788fe2

import Mathlib
theorem solution (p q W nu : Int)
    (_hp : 0 ≤ p) (hq : 0 < q) (hpq : p ≤ q) (_hW : 0 ≤ W) (_hnu : 0 ≤ nu) :
    q * (p * W + (q - p) * nu) ≤ (2 * q - p) * (p * W) ∨
    q * (p * W + (q - p) * nu) ≤ (2 * q - p) * (q * nu) := by
  by_cases h : q * nu ≤ p * W
  · left; nlinarith [mul_nonneg (sub_nonneg.2 hpq) (sub_nonneg.2 h)]
  · right; have h' : p * W ≤ q * nu := by omega
    nlinarith [mul_nonneg hq.le (sub_nonneg.2 h')]
