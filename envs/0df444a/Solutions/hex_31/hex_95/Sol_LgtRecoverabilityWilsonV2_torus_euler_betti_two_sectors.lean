-- Prove2me | solution 1 for LgtRecoverabilityWilsonV2.torus_euler_betti_two_sectors
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T06:53:46.489519+00:00
-- url     : https://prove2.me/submissions/2df7c0ba-0a90-48fe-9b63-ad21f3e649f1

import Definitions.hex_7e.hex_09.Def_LgtRecoverabilityWilsonV2_8DTTKP

open LgtRecoverabilityWilsonV2

theorem solution (Lx Ly : Nat) (hLx : 1 ≤ Lx) (hLy : 1 ≤ Ly) :
    let V := Lx * Ly
    let E := 2 * (Lx * Ly)
    let P := Lx * Ly
    1 ≤ P ∧ E - (V - 1) = (P - 1) + 2 := by
  intro V E P
  have h : 1 ≤ Lx * Ly := Nat.mul_pos hLx hLy
  simp only [V, E, P]
  omega
