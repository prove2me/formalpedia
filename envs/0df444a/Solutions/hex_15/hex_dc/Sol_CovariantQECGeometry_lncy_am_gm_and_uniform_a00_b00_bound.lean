-- Prove2me | solution 1 for CovariantQECGeometry.lncy_am_gm_and_uniform_a00_b00_bound
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T04:56:14.265424+00:00
-- url     : https://prove2.me/submissions/21a19520-464a-4eab-8170-13849ff92066

import Mathlib
import Definitions.hex_d1.hex_b2.Def_CovariantQECGeometry_9BFTV5
open CovariantQECGeometry

theorem solution (u v g d : Int) (hg : 0 < g) (hgd : g < d) :
    2 * (u ^ 2 + v ^ 2) - (u + v) ^ 2 = (u - v) ^ 2
    ∧ 0 ≤ (u - v) ^ 2
    ∧ (d ^ 2 + (d - g) ^ 2) ^ 2 = 4 * d ^ 2 * (d ^ 2 - 2 * d * g + 2 * g ^ 2) - g ^ 3 * (4 * d - g)
    ∧ 0 < g ^ 3 * (4 * d - g) := by
  refine ⟨by ring, sq_nonneg _, by ring, ?_⟩
  have : 0 < 4 * d - g := by linarith
  positivity
