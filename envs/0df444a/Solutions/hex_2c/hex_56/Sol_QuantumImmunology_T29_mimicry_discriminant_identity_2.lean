-- Prove2me | solution 2 for QuantumImmunology.T29_mimicry_discriminant_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T22:59:01.180668+00:00
-- url     : https://prove2.me/submissions/349b2b55-6b7c-40a6-baee-e29fcb47b6df

import Theorems.hex_2f.hex_62.Thm_QuantumImmunology_sq_sub_eq

open QuantumImmunology

theorem solution (r x S : Int) :
    (S - r) * (S - r) + 4 * (r * (S - x)) = (S + r) * (S + r) - 4 * (r * x) := by
  rw [sq_sub_eq, Int.mul_sub]
  have hadd : (S + r) * (S + r) = S * S + 2 * (S * r) + r * r := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm r S]; omega
  have hsr : r * S = S * r := Int.mul_comm r S
  rw [hadd, hsr]
  omega
