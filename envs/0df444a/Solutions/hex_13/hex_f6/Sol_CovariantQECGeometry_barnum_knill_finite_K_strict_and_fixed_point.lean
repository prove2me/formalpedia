-- Prove2me | solution 1 for CovariantQECGeometry.barnum_knill_finite_K_strict_and_fixed_point
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T04:55:41.747462+00:00
-- url     : https://prove2.me/submissions/64b953de-d2c7-4a01-b321-efec994d8297

import Definitions.hex_d1.hex_b2.Def_CovariantQECGeometry_9BFTV5

open CovariantQECGeometry

theorem solution (K p q : Int) (hpq : p < q) :
    p ^ 2 * (K ^ 2 - 1) < p ^ 2 * (K ^ 2 - 1) + (q - p) ^ 2
    ∧ 1 * (K ^ 2 - 1) + (K ^ 2 - 1) ^ 2 = K ^ 2 * (K ^ 2 - 1) := by
  constructor
  · have hpos : 0 < q - p := by omega
    have hsq : 0 < (q - p) * (q - p) := Int.mul_pos hpos hpos
    grind
  · grind
