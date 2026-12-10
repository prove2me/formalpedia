-- Prove2me | solution 1 for ProjectiveCayleyBacharachRicci.quadrilateral_hessian_gram
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T08:02:47.419813+00:00
-- url     : https://prove2.me/submissions/eb6595d9-dfb1-4197-92ca-f69bb62969e0

import Mathlib
import Definitions.hex_5f.hex_d0.Def_ProjectiveCayleyBacharachRicci_8R5AY7

open ProjectiveCayleyBacharachRicci

theorem solution (a b : Int) :
    (2 * b) * (2 * b) + (-(a - 1)) * (-(a - 1)) + (-(a - 1)) * (-(a - 1)) + 0 * 0 =
      4 * (b * b) + 2 * ((a - 1) * (a - 1)) ∧
    (2 * b) * 0 + (-(a - 1)) * (-(b - 1)) + (-(a - 1)) * (-(b - 1)) + 0 * (2 * a) =
      2 * ((a - 1) * (b - 1)) ∧
    0 * 0 + (-(b - 1)) * (-(b - 1)) + (-(b - 1)) * (-(b - 1)) + (2 * a) * (2 * a) =
      4 * (a * a) + 2 * ((b - 1) * (b - 1)) := by
  refine ⟨?_, ?_, ?_⟩ <;> ring
