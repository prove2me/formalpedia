-- Prove2me | solution 1 for RecoveryStorage3SUM.Tradeoff.others_by_sum
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T23:39:09.794339+00:00
-- url     : https://prove2.me/submissions/b91750e9-4360-4212-a146-c77c4efc00f3

import Mathlib
set_option autoImplicit false
open Pointwise in
theorem solution (A B Cs : Finset ℤ) (p c : ℤ) :
    ((A ×ˢ B).filter (fun x => x.1 + x.2 ∉ Cs ∧ x.1 + x.2 ≠ c ∧ (x.1 + x.2) % p = c % p)).card =
      ∑ s ∈ (A + B).filter (fun s => s ∉ Cs ∧ s ≠ c ∧ s % p = c % p),
        ((A ×ˢ B).filter (fun x => x.1 + x.2 = s)).card := by
  rw [Finset.card_eq_sum_card_fiberwise (f := fun x : ℤ × ℤ => x.1 + x.2)
    (t := (A + B).filter (fun s => s ∉ Cs ∧ s ≠ c ∧ s % p = c % p))]
  · apply Finset.sum_congr rfl
    intro s hs
    rw [Finset.mem_filter] at hs
    congr 1
    ext x
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨⟨hx, _⟩, h⟩; exact ⟨hx, h⟩
    · rintro ⟨hx, h⟩; rw [h]; exact ⟨⟨hx, hs.2⟩, rfl⟩
  · intro x hx
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hx
    rw [Finset.mem_coe, Finset.mem_filter]
    exact ⟨Finset.add_mem_add hx.1.1 hx.1.2, hx.2⟩
