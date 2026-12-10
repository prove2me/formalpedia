-- Prove2me | solution 1 for ProjectiveCayleyBacharachRicci.quadrilateral_quadrics_and_jacobians
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T08:02:31.418205+00:00
-- url     : https://prove2.me/submissions/30646ce5-a522-41d3-8d14-6570619cfeed

import Definitions.hex_5f.hex_d0.Def_ProjectiveCayleyBacharachRicci_8R5AY7

open ProjectiveCayleyBacharachRicci

theorem solution (a b : Int) :
    (b * a * (a - 1) - (a - 1) * a * b = 0) ∧
    (a * b * (b - 1) - (b - 1) * a * b = 0) ∧
    ((-b) * (-a) - 0 * 0 = a * b) ∧
    (b * (-(b - 1) - a) - (-(a - 1)) * 0 = -b * (a + b - 1)) ∧
    ((-(a - 1) - b) * a - 0 * (-(b - 1)) = -a * (a + b - 1)) ∧
    ((b * (2 * a - 1) - (a - 1) * b) * (a * (2 * b - 1) - (b - 1) * a) -
      (-(a - 1) * a) * (-(b - 1) * b) = a * b * (a + b - 1)) := by
  grind
