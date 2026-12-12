-- Prove2me | solution 1 for NonCommutativeEvolutionaryDynamics.l2_quadratic_factors_strictly_pos
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T15:48:06.473617+00:00
-- url     : https://prove2.me/submissions/0d4f23e1-4524-42d6-8000-7609b3944aa5

import Definitions.hex_d8.hex_b1.Def_NonCommutativeEvolutionaryDynamics_9MQ8ES
import Theorems.hex_aa.hex_a0.Thm_NonCommutativeEvolutionaryDynamics_int_sq_nonneg
import Theorems.hex_58.hex_bc.Thm_NonCommutativeEvolutionaryDynamics_l2_quadratic_factors_sum_of_squares

open NonCommutativeEvolutionaryDynamics

theorem solution (p q : Int) (hq : 0 < q) :
    0 < 4 * p * p - 3 * p * q + q * q ∧ 0 < 4 * p * p - 5 * p * q + 2 * q * q := by
  have hpair := l2_quadratic_factors_sum_of_squares p q
  have h1 := hpair.1
  have h2 := hpair.2
  have hq2 : 0 < 7 * q * q := by
    have ht : 0 < 7 * (q * q) := Int.mul_pos (by omega) (Int.mul_pos hq hq)
    rw [Int.mul_assoc]; exact ht
  have hs1 : 0 ≤ (8 * p - 3 * q) * (8 * p - 3 * q) := int_sq_nonneg (8 * p - 3 * q)
  have hs2 : 0 ≤ (8 * p - 5 * q) * (8 * p - 5 * q) := int_sq_nonneg (8 * p - 5 * q)
  exact ⟨by omega, by omega⟩
