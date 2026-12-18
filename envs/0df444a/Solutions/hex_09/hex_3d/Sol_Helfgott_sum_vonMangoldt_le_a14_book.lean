-- Prove2me | solution 1 for Helfgott.sum_vonMangoldt_le_a14_book
-- status  : ACCEPTED   (prove)
-- author  : @amenyxia
-- created : 2026-12-18T02:35:15.871099+00:00
-- url     : https://prove2.me/submissions/39838a9b-b5ff-4b3e-875e-66688452e711

import Mathlib
import Theorems.hex_74.hex_f5.Thm_Helfgott_sum_vonMangoldt_le_a14

open Finset Real

theorem solution :
    ∀ y : ℝ, 2.5e7 ≤ y →
      ∑ n ∈ Icc 1 ⌊y⌋₊, (ArithmeticFunction.vonMangoldt n : ℝ) ≤ 1.0004 * y := by
  intro y hy
  exact Helfgott.sum_vonMangoldt_le_a14 y hy