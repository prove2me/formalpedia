-- Prove2me | solution 2 for LgtRecoverabilityWilsonV2.torus_euler_betti_two_sectors
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T06:58:40.86938+00:00
-- url     : https://prove2.me/submissions/9f9245a8-05b8-4f8e-b29f-189b8df89d8e

import Definitions.hex_7e.hex_09.Def_LgtRecoverabilityWilsonV2_8DTTKP

open LgtRecoverabilityWilsonV2

theorem solution (Lx Ly : Nat) (hLx : 1 ≤ Lx) (hLy : 1 ≤ Ly) :
    let V := Lx * Ly
    let E := 2 * (Lx * Ly)
    let P := Lx * Ly
    1 ≤ P ∧ E - (V - 1) = (P - 1) + 2 := by
  have hP : 0 < Lx * Ly := Nat.mul_pos (by omega) (by omega)
  omega
