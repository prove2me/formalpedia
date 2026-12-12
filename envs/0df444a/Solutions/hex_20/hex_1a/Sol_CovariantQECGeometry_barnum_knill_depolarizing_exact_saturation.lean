-- Prove2me | solution 1 for CovariantQECGeometry.barnum_knill_depolarizing_exact_saturation
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T04:55:58.534759+00:00
-- url     : https://prove2.me/submissions/e301c43d-0aa5-440a-98bb-5435a9df0548

import Definitions.hex_d1.hex_b2.Def_CovariantQECGeometry_9BFTV5

open CovariantQECGeometry

theorem solution (K a b : Int) :
    (a * (K ^ 2 - 1) + b) ^ 2 * (K ^ 2 - 1) + (b * K ^ 2 - (a * (K ^ 2 - 1) + b)) ^ 2
    = (a ^ 2 * (K ^ 2 - 1) + b ^ 2) * K ^ 2 * (K ^ 2 - 1) := by
  grind
