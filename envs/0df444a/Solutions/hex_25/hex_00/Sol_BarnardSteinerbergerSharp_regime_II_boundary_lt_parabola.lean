-- Prove2me | solution 1 for BarnardSteinerbergerSharp.regime_II_boundary_lt_parabola
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T10:54:33.131056+00:00
-- url     : https://prove2.me/submissions/7e4f71b0-a0b0-4c9a-930d-f5f8c2bc44e2

theorem solution :
    (314160 + 400000 : Int) * (314160 + 400000) * 10000 * 10000 <
      8 * 314159 * 314159 * 8038 * 8038 := by decide
