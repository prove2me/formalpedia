-- Prove2me | solution 1 for Airr_9WBRNC.Width3GlobalEightTwentyFifths.thm51_grothendieck_coords_exact
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T08:48:24.70965+00:00
-- url     : https://prove2.me/submissions/bc84bab7-6a0d-4428-9d48-2b8811f2c873

import Mathlib

theorem solution (rt lA lB D mu : Int)
    (hsum : rt + lA + lB = D) :
    rt * mu + lA * mu + lB * mu = D * mu ∧
    (lA * mu) * (lB * mu) = (lA * lB) * (mu * mu) := by
  subst hsum; constructor <;> ring
