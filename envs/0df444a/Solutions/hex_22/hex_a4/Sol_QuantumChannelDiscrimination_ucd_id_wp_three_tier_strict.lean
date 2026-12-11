-- Prove2me | solution 1 for QuantumChannelDiscrimination.ucd_id_wp_three_tier_strict
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T04:11:21.435435+00:00
-- url     : https://prove2.me/submissions/9ef5998e-2313-4f17-9e26-3cc93eb29413

import Definitions.hex_23.hex_4e.Def_QuantumChannelDiscrimination_8VJRWE

open QuantumChannelDiscrimination

theorem solution (d : Int) (hd : 2 ≤ d) :
    (d - 1) * d < d * d ∧
    (d - 1) * (d + 2) - d * d = d - 2 ∧
    0 ≤ (d - 1) * (d + 2) - d * d := by
  have h1 : d * d - (d - 1) * d = d := by rw [Int.sub_mul, Int.one_mul]; omega
  have h2 : (d - 1) * (d + 2) - d * d = d - 2 := by
    have ha : (d - 1) * (d + 2) = d * d + d - 2 := by
      rw [Int.sub_mul, Int.mul_add, Int.one_mul, Int.mul_comm d 2, Int.two_mul]; omega
    omega
  exact ⟨by omega, h2, by omega⟩
