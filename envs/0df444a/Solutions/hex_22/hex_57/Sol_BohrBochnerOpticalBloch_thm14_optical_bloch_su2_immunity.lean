-- Prove2me | solution 1 for BohrBochnerOpticalBloch.thm14_optical_bloch_su2_immunity
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T04:36:01.254911+00:00
-- url     : https://prove2.me/submissions/11c5ae8b-9105-446f-a879-6018f15583fd

import Mathlib

theorem solution (gd gu gp : Int) :
    (gd - 2 * gp = 0 /\ gd - gu = 0 /\ 2 * gp - gu = 0) <-> (gd = gu /\ gd = 2 * gp) := by
  constructor <;> intro h <;> omega
