-- Prove2me | solution 1 for DistanceThreeEigSwitching.thm4_eisenstein_kernel_and_ratio_matching
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T16:24:33.558862+00:00
-- url     : https://prove2.me/submissions/ced14f90-6cdf-444b-b892-2fb0ba583726

import Definitions.hex_76.hex_0b.Def_DistanceThreeEigSwitchingCore_87HTDY

open DistanceThreeEigSwitching

theorem solution :
    (2 * (3 * (18 - 2) * 1 * (18 - 1) - 4 * 18 * (18 - 1)) = -(3 * (18 - 2) * 1 * (18 - 1))) ∧
    (2 * (-(29 + 7)) = -(3 * (29 - 5))) ∧
    (∀ t : Int, t ≥ 6 → 3 * (-(t + 6)) < -(3 * (t - 2))) ∧
    (((-7 * 6 + 30) * (-7 * 6 + 30)) * 81 = 36 * (49 * 6 + 30)) ∧
    (((-6 * 10 + 45) * (-6 * 10 + 45)) * 99 = 55 * (36 * 10 + 45)) ∧
    (∀ k a b : Int,
      a * (k - 1) + b * k = a * k - a + b * k) := by
  refine ⟨rfl, rfl, ?_, rfl, rfl, ?_⟩
  · intro t ht; omega
  · intro k a b
    have : a * (k - 1) = a * k - a := by rw [Int.mul_sub, Int.mul_one]
    omega
