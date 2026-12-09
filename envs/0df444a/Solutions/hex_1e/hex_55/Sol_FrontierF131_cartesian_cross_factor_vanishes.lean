-- Prove2me | solution 1 for FrontierF131.cartesian_cross_factor_vanishes
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T22:45:51.497864+00:00
-- url     : https://prove2.me/submissions/257c25a4-58cb-478c-b5ae-bb8aea194f2e

theorem solution (a0 ai b0 bj : Int) :
    ((ai + b0) - (a0 + b0)) - ((ai + bj) - (a0 + bj)) = 0 := by
  omega
