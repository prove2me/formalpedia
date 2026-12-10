-- Prove2me | solution 2 for ProjectiveCayleyBacharachRicci.quadrilateral_hessian_gram
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T08:03:32.245677+00:00
-- url     : https://prove2.me/submissions/a30422b8-7784-4a80-a757-16c755b2af11

import Definitions.hex_5f.hex_d0.Def_ProjectiveCayleyBacharachRicci_8R5AY7

open ProjectiveCayleyBacharachRicci

theorem solution (a b : Int) :
    (2 * b) * (2 * b) + (-(a - 1)) * (-(a - 1)) + (-(a - 1)) * (-(a - 1)) + 0 * 0 =
      4 * (b * b) + 2 * ((a - 1) * (a - 1)) ∧
    (2 * b) * 0 + (-(a - 1)) * (-(b - 1)) + (-(a - 1)) * (-(b - 1)) + 0 * (2 * a) =
      2 * ((a - 1) * (b - 1)) ∧
    0 * 0 + (-(b - 1)) * (-(b - 1)) + (-(b - 1)) * (-(b - 1)) + (2 * a) * (2 * a) =
      4 * (a * a) + 2 * ((b - 1) * (b - 1)) := by
  grind
