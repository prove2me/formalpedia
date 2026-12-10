-- Prove2me | solution 1 for NeighbourlySimplicesUniqueness.k6_uniqueness_contradiction
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T19:35:57.693497+00:00
-- url     : https://prove2.me/submissions/c8937f04-1991-4e3f-b6c2-dedc87ffd791

theorem solution (r r2 : Nat) (hr : r ≥ 1) (hr2 : r2 + 1 ≤ r)
    (hfin : 46 * (78 * r - 46 * r2) ≤ 46 * 32 + 156) : False := by
  omega
