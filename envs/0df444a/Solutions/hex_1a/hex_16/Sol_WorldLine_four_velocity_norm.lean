-- Prove2me | solution 1 for WorldLine.four_velocity_norm
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T17:01:20.103222+00:00
-- url     : https://prove2.me/submissions/62e2238a-c4d1-4283-87ae-fa8aaa1f4b59

import Definitions.hex_04.hex_fd.Def_WorldLine

set_option autoImplicit false

open WorldLine

theorem solution (u : Sp) (hu : IsTimelike u) :
    mink (fourVelocity u) (fourVelocity u) = -1 := by
  have hneg : mink u u < 0 := hu
  have hpos : 0 < -(mink u u) := neg_pos.mpr hneg
  have hsqrt : Real.sqrt (-(mink u u)) ≠ 0 := (Real.sqrt_pos.2 hpos).ne'
  have hsq : Real.sqrt (-(mink u u)) ^ 2 = -(mink u u) := Real.sq_sqrt hpos.le
  have hform : mink (fourVelocity u) (fourVelocity u) =
      mink u u / Real.sqrt (-(mink u u)) ^ 2 := by
    simp only [mink, fourVelocity]
    ring
  rw [hform, hsq]
  simp [div_neg, ne_of_lt hneg]

