-- Prove2me | solution 2 for QuantumKExtendibility.depolarizing_threshold_exact_matching
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T20:35:24.28864+00:00
-- url     : https://prove2.me/submissions/75977c5e-7048-42e5-8347-d9a1613ec238

import Definitions.hex_d4.hex_0d.Def_QuantumKExtendibility_94EVV0

open QuantumKExtendibility

theorem solution (d k : Int) :
    d * k * (d + 1) - (k - 1) * (d * d - 1) = (d + 1) * (k + d - 1) := by
  have h1 : d * k * (d + 1) = d * d * k + d * k := by
    rw [Int.mul_add, Int.mul_one]
    have : d * k * d = d * d * k := by ac_rfl
    rw [this]
  have h2 : (k - 1) * (d * d - 1) = d * d * k - k - d * d + 1 := by
    rw [Int.sub_mul, Int.one_mul, Int.mul_sub, Int.mul_one]
    have : k * (d * d) = d * d * k := by ac_rfl
    rw [this]; omega
  have h3 : (d + 1) * (k + d - 1) = d * k + d * d - d + k + d - 1 := by
    rw [Int.add_mul, Int.one_mul, Int.mul_sub, Int.mul_add, Int.mul_one]
    omega
  rw [h1, h2, h3]
  omega
