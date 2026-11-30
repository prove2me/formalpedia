-- Prove2me | solution 1 for RecoveryStorage3SUM.Tradeoff.missed_pair_overcounts
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T17:10:54.982178+00:00
-- url     : https://prove2.me/submissions/b90b1bd0-5bec-4c05-a6a5-49c1c45ddaee

import Mathlib
set_option autoImplicit false
theorem solution (Q out : Finset (ℤ × ℤ)) (c : ℤ) (x : ℤ × ℤ) (hxQ : x ∈ Q)
    (hxc : x.1 + x.2 ≠ c) (hxo : x ∉ out) :
    ((Q.filter (fun x => x.1 + x.2 = c)).card : ℤ) <
      (Q.card : ℤ) - ((out ∩ Q).filter (fun x => x.1 + x.2 ≠ c)).card := by
  have hsub : (out ∩ Q).filter (fun x => x.1 + x.2 ≠ c) ⊂ Q.filter (fun x => ¬ (x.1 + x.2 = c)) := by
    rw [Finset.ssubset_iff_of_subset]
    · refine ⟨x, Finset.mem_filter.mpr ⟨hxQ, hxc⟩, ?_⟩
      intro h
      rw [Finset.mem_filter, Finset.mem_inter] at h
      exact hxo h.1.1
    · intro y hy
      rw [Finset.mem_filter, Finset.mem_inter] at hy
      exact Finset.mem_filter.mpr ⟨hy.1.2, hy.2⟩
  have hlt := Finset.card_lt_card hsub
  have hsplit := Finset.card_filter_add_card_filter_not (s := Q)
    (p := fun x : ℤ × ℤ => x.1 + x.2 = c)
  omega
