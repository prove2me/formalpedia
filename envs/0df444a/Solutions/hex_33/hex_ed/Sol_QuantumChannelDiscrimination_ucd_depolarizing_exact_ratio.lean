-- Prove2me | solution 1 for QuantumChannelDiscrimination.ucd_depolarizing_exact_ratio
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T04:11:37.968549+00:00
-- url     : https://prove2.me/submissions/2b845152-d041-4730-9e4a-456914a6117e

import Definitions.hex_23.hex_4e.Def_QuantumChannelDiscrimination_8VJRWE

open QuantumChannelDiscrimination

theorem solution (d : Int) (hd : 2 ≤ d) :
    d * d - 1 = (d - 1) * (d + 1) ∧
    (d * d - 1) * d - (d - 1) * (d * d) = d * (d - 1) ∧
    0 < d * (d - 1) := by
  have h1 : d * d - 1 = (d - 1) * (d + 1) := by
    rw [Int.sub_mul, Int.mul_add, Int.mul_one, Int.one_mul]; omega
  have h2 : (d * d - 1) * d - (d - 1) * (d * d) = d * (d - 1) := by
    rw [Int.sub_mul, Int.sub_mul, Int.one_mul, Int.one_mul]
    have ha : d * d * d = d * (d * d) := by ac_rfl
    have hb : d * (d - 1) = d * d - d := by rw [Int.mul_sub, Int.mul_one]
    rw [ha, hb]; omega
  exact ⟨h1, h2, Int.mul_pos (by omega) (by omega)⟩
