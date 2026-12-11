-- Prove2me | solution 1 for Width3Beyond3Tenths.thm32_swap_coupling_bounds
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T09:28:33.437495+00:00
-- url     : https://prove2.me/submissions/93efa293-aaf4-432b-b83d-16f74fd8f9c2

import Definitions.hex_fe.hex_04.Def_Width3Beyond3Tenths_8TNSXG

open Width3Beyond3Tenths

theorem solution
    (S y z v w q : Int)
    (hvy : v + q ≤ y * S) (hwz : w + q ≤ z * S) (hq : y * z ≤ q) :
    v ≤ y * (S - z) ∧ w ≤ z * (S - y) := by
  have e1 : y * (S - z) = y * S - y * z := Int.mul_sub y S z
  have e2 : z * (S - y) = z * S - z * y := Int.mul_sub z S y
  have c1 : z * y = y * z := Int.mul_comm z y
  exact ⟨by omega, by omega⟩
