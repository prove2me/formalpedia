-- Prove2me | solution 1 for QuantumChannelDiscrimination.wh_multicopy_strict_ea_gap
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T04:09:40.264351+00:00
-- url     : https://prove2.me/submissions/7c429375-586b-4ea4-a847-326e5ca6b74e

import Definitions.hex_23.hex_4e.Def_QuantumChannelDiscrimination_8VJRWE

open QuantumChannelDiscrimination

theorem solution (d N : Nat) (hd : 2 ≤ d) :
    0 < 2 * (d - 1) ^ N ∧ 0 < (d + 1) ^ N := by
  exact ⟨Nat.mul_pos (by omega) (Nat.pow_pos (by omega)), Nat.pow_pos (by omega)⟩
