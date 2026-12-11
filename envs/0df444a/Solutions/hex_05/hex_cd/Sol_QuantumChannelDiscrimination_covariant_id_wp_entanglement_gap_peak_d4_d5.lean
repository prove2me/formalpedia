-- Prove2me | solution 1 for QuantumChannelDiscrimination.covariant_id_wp_entanglement_gap_peak_d4_d5
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T04:08:21.598294+00:00
-- url     : https://prove2.me/submissions/13abae30-a76a-4369-90ea-19c0de9b5feb

import Definitions.hex_23.hex_4e.Def_QuantumChannelDiscrimination_8VJRWE

open QuantumChannelDiscrimination

theorem solution (d : Int) :
    d * (d + 1) - 10 * (d - 2) = (d - 4) * (d - 5) ∧
    0 ≤ (d - 4) * (d - 5) := by
  have heq : d * (d + 1) - 10 * (d - 2) = (d - 4) * (d - 5) := by
    have h1 : d * (d + 1) = d * d + d := by rw [Int.mul_add, Int.mul_one]
    have h2 : (d - 4) * (d - 5) = d * d - 9 * d + 20 := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
      have ha : d * 5 = 5 * d := Int.mul_comm d 5
      rw [ha]; omega
    rw [h1, h2]; omega
  refine ⟨heq, ?_⟩
  rcases Int.le_total d 4 with hle | hge
  · have h1 : 0 ≤ -(d - 4) := by omega
    have h2 : 0 ≤ -(d - 5) := by omega
    have hm : (-(d - 4)) * (-(d - 5)) = (d - 4) * (d - 5) := Int.neg_mul_neg _ _
    rw [← hm]; exact Int.mul_nonneg h1 h2
  · rcases Int.le_total 5 d with hge5 | hle5
    · exact Int.mul_nonneg (by omega) (by omega)
    · have hd4 : d = 4 ∨ d = 5 := by omega
      rcases hd4 with rfl | rfl <;> omega
