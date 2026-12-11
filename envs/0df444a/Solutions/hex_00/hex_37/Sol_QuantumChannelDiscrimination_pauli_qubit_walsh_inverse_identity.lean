-- Prove2me | solution 1 for QuantumChannelDiscrimination.pauli_qubit_walsh_inverse_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T04:09:57.048994+00:00
-- url     : https://prove2.me/submissions/df0675da-7bbf-4f8a-80dd-76a3434e1046

import Definitions.hex_23.hex_4e.Def_QuantumChannelDiscrimination_8VJRWE

open QuantumChannelDiscrimination

theorem solution (d0 dx dy dz : Int) (hsum : d0 + dx + dy + dz = 0) :
    let lx := d0 + dx - dy - dz
    let ly := d0 - dx + dy - dz
    let lz := d0 - dx - dy + dz
    lx + ly + lz = 4 * d0 ∧
    lx - ly - lz = 4 * dx ∧
    -lx + ly - lz = 4 * dy ∧
    -lx - ly + lz = 4 * dz := by
  omega
