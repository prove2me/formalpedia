-- Prove2me | solution 1 for RecoveryStorage3SUM.Tradeoff.marked_pairs_le
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T21:24:05.782222+00:00
-- url     : https://prove2.me/submissions/7c043683-0dc0-478e-a7c7-5d5d53a81273

import Mathlib
set_option autoImplicit false
theorem solution (Ahat B : Finset ℤ) (c : ℤ) :
    ((Ahat ×ˢ B).filter (fun x => x.1 + x.2 = c)).card ≤ Ahat.card := by
  apply Finset.card_le_card_of_injOn Prod.fst
  · intro x hx
    simp only [Finset.coe_filter, Finset.mem_product, Set.mem_ofPred_eq] at hx
    exact hx.1.1
  · intro x hx y hy hxy
    simp only [Finset.coe_filter, Finset.mem_product, Set.mem_ofPred_eq] at hx hy
    have h2 : x.2 = y.2 := by
      have : x.1 = y.1 := hxy
      omega
    exact Prod.ext hxy h2
