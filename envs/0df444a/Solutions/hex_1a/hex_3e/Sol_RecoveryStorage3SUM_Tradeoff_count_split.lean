-- Prove2me | solution 1 for RecoveryStorage3SUM.Tradeoff.count_split
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T15:12:05.154473+00:00
-- url     : https://prove2.me/submissions/bfe4f1a1-9c8b-47da-85b9-bd6854c65262

import Mathlib

set_option autoImplicit false

theorem solution (P out : Finset (ℤ × ℤ)) (Cstar : Finset ℤ) (c : ℤ)
    (hout : out ⊆ P.filter (fun x => x.1 + x.2 ∉ Cstar)) :
    ((P.filter (fun x => x.1 + x.2 = c)).card : ℤ) ≤
        (P.card : ℤ) - (out.filter (fun x => x.1 + x.2 ≠ c)).card ∧
      (out = P.filter (fun x => x.1 + x.2 ∉ Cstar) →
        (∀ x ∈ P, x.1 + x.2 ∈ Cstar → x.1 + x.2 = c) →
        (P.card : ℤ) - (out.filter (fun x => x.1 + x.2 ≠ c)).card =
          (P.filter (fun x => x.1 + x.2 = c)).card) := by
  have hsplit := Finset.card_filter_add_card_filter_not (s := P) (fun x : ℤ × ℤ => x.1 + x.2 = c)
  have hsub : out.filter (fun x => x.1 + x.2 ≠ c) ⊆ P.filter (fun x => ¬ x.1 + x.2 = c) := by
    intro x hx
    rw [Finset.mem_filter] at hx ⊢
    exact ⟨(Finset.mem_filter.mp (hout hx.1)).1, hx.2⟩
  have hle := Finset.card_le_card hsub
  refine ⟨by omega, fun hEq hclean => ?_⟩
  have heq : out.filter (fun x => x.1 + x.2 ≠ c) = P.filter (fun x => ¬ x.1 + x.2 = c) := by
    apply Finset.Subset.antisymm hsub
    intro x hx
    rw [Finset.mem_filter] at hx ⊢
    refine ⟨?_, hx.2⟩
    rw [hEq, Finset.mem_filter]
    exact ⟨hx.1, fun hm => hx.2 (hclean x hx.1 hm)⟩
  rw [heq]
  omega
