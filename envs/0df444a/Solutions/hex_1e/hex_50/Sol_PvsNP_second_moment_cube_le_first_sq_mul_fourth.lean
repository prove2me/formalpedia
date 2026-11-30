-- Prove2me | solution 1 for PvsNP.second_moment_cube_le_first_sq_mul_fourth
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-11-28T00:02:14.940455+00:00
-- url     : https://prove2.me/submissions/af947a5e-63d2-407c-9679-cd12d90c68e1

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring

set_option autoImplicit false

theorem solution {Sample : Type*} (samples : Finset Sample)
    (mass value : Sample → ℝ) (massNonneg : ∀ j ∈ samples, 0 ≤ mass j)
    (valueNonneg : ∀ j ∈ samples, 0 ≤ value j) :
    (∑ j ∈ samples, mass j * value j ^ 2) ^ 3 ≤
      (∑ j ∈ samples, mass j * value j) ^ 2 * ∑ j ∈ samples, mass j * value j ^ 4 := by
  let first := ∑ j ∈ samples, mass j * value j
  let second := ∑ j ∈ samples, mass j * value j ^ 2
  let third := ∑ j ∈ samples, mass j * value j ^ 3
  let fourth := ∑ j ∈ samples, mass j * value j ^ 4
  change second ^ 3 ≤ first ^ 2 * fourth
  have firstThird : second ^ 2 ≤ first * third := by
    apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul samples
    · exact fun j h => mul_nonneg (massNonneg j h) (valueNonneg j h)
    · exact fun j h => mul_nonneg (massNonneg j h) (pow_nonneg (valueNonneg j h) 3)
    · intro j _
      exact le_of_eq (by ring)
  have secondFourth : third ^ 2 ≤ second * fourth := by
    apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul samples
    · exact fun j h => mul_nonneg (massNonneg j h) (sq_nonneg _)
    · exact fun j h => mul_nonneg (massNonneg j h) (pow_nonneg (valueNonneg j h) 4)
    · intro j _
      exact le_of_eq (by ring)
  have secondNonneg : 0 ≤ second :=
    Finset.sum_nonneg fun j h => mul_nonneg (massNonneg j h) (sq_nonneg _)
  rcases eq_or_lt_of_le secondNonneg with zero | positive
  · rw [← zero]
    simpa using mul_nonneg (sq_nonneg first)
      (Finset.sum_nonneg fun j h => mul_nonneg (massNonneg j h) (pow_nonneg (valueNonneg j h) 4))
  · have multiplied : second ^ 3 * second ≤ (first ^ 2 * fourth) * second := by
      calc
        _ = (second ^ 2) ^ 2 := by ring
        _ ≤ (first * third) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) firstThird _
        _ = first ^ 2 * third ^ 2 := by ring
        _ ≤ first ^ 2 * (second * fourth) := mul_le_mul_of_nonneg_left secondFourth (sq_nonneg _)
        _ = _ := by ring
    exact le_of_mul_le_mul_right multiplied positive
