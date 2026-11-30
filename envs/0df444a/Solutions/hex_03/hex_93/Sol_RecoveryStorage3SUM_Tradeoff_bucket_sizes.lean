-- Prove2me | solution 1 for RecoveryStorage3SUM.Tradeoff.bucket_sizes
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T22:41:22.788366+00:00
-- url     : https://prove2.me/submissions/d799cc65-11b2-47cc-8030-475bb68c3d2d

import Mathlib
set_option autoImplicit false
theorem solution (B : Finset ℤ) (p : ℤ) (hp : 0 < p) :
    ∑ r ∈ Finset.Ico 0 p, (B.filter (fun b => b % p = r)).card = B.card := by
  symm
  apply Finset.card_eq_sum_card_fiberwise
  intro b _
  rw [Finset.mem_coe, Finset.mem_Ico]
  exact ⟨Int.emod_nonneg b hp.ne', Int.emod_lt_of_pos b hp⟩
