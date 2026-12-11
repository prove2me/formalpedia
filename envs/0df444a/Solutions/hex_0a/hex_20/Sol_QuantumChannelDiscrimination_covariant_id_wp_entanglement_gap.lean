-- Prove2me | solution 1 for QuantumChannelDiscrimination.covariant_id_wp_entanglement_gap
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T04:08:10.081618+00:00
-- url     : https://prove2.me/submissions/2f068743-4524-4856-b694-e0540283f425

import Definitions.hex_23.hex_4e.Def_QuantumChannelDiscrimination_8VJRWE

open QuantumChannelDiscrimination

theorem solution (d : Int) :
    2 * (d - 1) * (d + 2) - 2 * (d * d) = 2 * (d - 2) := by
  have h1 : (d - 1) * (d + 2) = d * d + d - 2 := by
    rw [Int.sub_mul, Int.mul_add, Int.one_mul, Int.mul_comm d 2, Int.two_mul]; omega
  rw [Int.mul_assoc, h1, Int.mul_sub, Int.mul_add]; omega
