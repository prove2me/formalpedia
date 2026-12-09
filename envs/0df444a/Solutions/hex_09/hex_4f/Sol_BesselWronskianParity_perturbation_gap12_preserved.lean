-- Prove2me | solution 1 for BesselWronskianParity.perturbation_gap12_preserved
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T17:03:17.560766+00:00
-- url     : https://prove2.me/submissions/99375eac-6a8d-4d4c-b478-246d46b455d0

import Definitions.hex_8e.hex_85.Def_BesselWronskianParity_9X38F6

open BesselWronskianParity

theorem solution
    (B1 B2 D12 h : Int)
    (hB1 : 0 < B1) (hB2 : 0 < B2)
    (hh_lo : -(D12 * B1 * B2) < 2 * h * (2 * B2 + B1))
    (hh_hi : 2 * h * (2 * B2 + B1) < D12 * B1 * B2) :
    D12 * B1 * B2 < 2 * (D12 * B1 * B2 + h * (B1 - 2 * B2)) := by
  by_cases hp : 0 ≤ h
  · have hpos : 0 ≤ 4 * h * B1 := Int.mul_nonneg (by omega) (by omega)
    have hid : 2 * (D12 * B1 * B2 + h * (B1 - 2 * B2)) - D12 * B1 * B2
        = (D12 * B1 * B2 - 2 * h * (2 * B2 + B1)) + 4 * h * B1 := by grind
    omega
  · have hpos : 0 ≤ 8 * (-h) * B2 := Int.mul_nonneg (by omega) (by omega)
    have hid : 2 * (D12 * B1 * B2 + h * (B1 - 2 * B2)) - D12 * B1 * B2
        = (D12 * B1 * B2 + 2 * h * (2 * B2 + B1)) + 8 * (-h) * B2 := by grind
    omega
