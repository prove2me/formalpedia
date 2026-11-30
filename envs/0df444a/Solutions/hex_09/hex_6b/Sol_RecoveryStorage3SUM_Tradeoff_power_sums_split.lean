-- Prove2me | solution 1 for RecoveryStorage3SUM.Tradeoff.power_sums_split
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T23:45:04.20879+00:00
-- url     : https://prove2.me/submissions/fe0b202d-8dd1-4644-a295-a47039d6ecbc

import Mathlib
set_option autoImplicit false
theorem solution (A : Finset ℤ) (p : ℤ) (hp : 0 < p) (e : ℕ) :
    ∑ u ∈ Finset.Ico 0 p, ∑ a ∈ A.filter (fun a => a % p = u), a ^ e = ∑ a ∈ A, a ^ e := by
  apply Finset.sum_fiberwise_of_maps_to
  intro a _
  rw [Finset.mem_Ico]
  exact ⟨Int.emod_nonneg a hp.ne', Int.emod_lt_of_pos a hp⟩
