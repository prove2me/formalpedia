-- Prove2me | solution 1 for FunctionalBatchCodes.T01_single_line_counting_bound
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T12:12:36.577756+00:00
-- url     : https://prove2.me/submissions/d71b9546-49d1-4840-88a9-4c6e5eb845f0

theorem solution (n nL t s1 s2 : Nat)
    (ht : t = s1 + s2) (hs1 : s1 ≤ nL) (hs2 : 2 * s2 ≤ n - nL) (hnL : nL ≤ n) :
    2 * t ≤ n + nL := by omega
