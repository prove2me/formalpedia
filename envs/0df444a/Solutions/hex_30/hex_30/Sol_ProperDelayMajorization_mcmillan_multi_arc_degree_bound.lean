-- Prove2me | solution 1 for ProperDelayMajorization.mcmillan_multi_arc_degree_bound
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T15:22:43.74316+00:00
-- url     : https://prove2.me/submissions/c6de17c8-caf7-49c7-a435-caa584f1e793

import Definitions.hex_4d.hex_2c.Def_ProperDelayMajorization_9ZSVFM

open ProperDelayMajorization ProperDelayMajorization.GInt ProperDelayMajorization.Herm2 GInt Herm2

theorem solution {sumGamma totalTrace piNum n : Int}
    (harc : 2 * sumGamma ≤ totalTrace)
    (htopo : totalTrace ≤ 2 * piNum * n) :
    sumGamma ≤ piNum * n := by
  have hassoc : 2 * piNum * n = 2 * (piNum * n) := Int.mul_assoc 2 piNum n
  omega
