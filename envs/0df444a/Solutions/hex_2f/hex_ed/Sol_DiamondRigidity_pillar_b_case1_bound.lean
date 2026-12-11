-- Prove2me | solution 1 for DiamondRigidity.pillar_b_case1_bound
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T21:39:33.782244+00:00
-- url     : https://prove2.me/submissions/30f53951-28c6-47e7-968b-821fae06e2c0

theorem solution (n maxA minX fsize : Nat)
    (hXle : minX ≤ n)
    (hsep : maxA ≥ minX + 1 → fsize ≥ (maxA + 1) + (n - minX + 1))
    (hcomp : minX ≥ maxA → fsize ≥ n + 2 + minX - maxA) :
    fsize ≥ n + 2 := by omega
