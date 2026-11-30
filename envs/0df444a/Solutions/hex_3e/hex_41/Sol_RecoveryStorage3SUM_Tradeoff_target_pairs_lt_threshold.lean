-- Prove2me | solution 1 for RecoveryStorage3SUM.Tradeoff.target_pairs_lt_threshold
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T17:43:00.13173+00:00
-- url     : https://prove2.me/submissions/08aa650c-565f-458b-a0ce-92a558a48fde

import Mathlib
set_option autoImplicit false
theorem solution (A B Cstar : Finset ℤ) (M : Finset (ℤ × ℤ)) (c : ℤ) (T : ℕ)
    (hheavy : ∀ s : ℤ, T ≤ (A.filter (fun a => s - a ∈ B)).card → s ∈ Cstar)
    (hM : ∀ x ∈ M, x.1 ∈ A ∧ x.2 ∈ B ∧ x.1 + x.2 ∉ Cstar) (hT : 0 < T) :
    (M.filter (fun x => x.1 + x.2 = c)).card < T := by
  by_cases hc : c ∈ Cstar
  · have : M.filter (fun x => x.1 + x.2 = c) = ∅ := by
      apply Finset.filter_eq_empty_iff.mpr
      intro x hx hxc
      exact (hM x hx).2.2 (hxc ▸ hc)
    rw [this]; exact hT
  · have hlt : (A.filter (fun a => c - a ∈ B)).card < T := by
      by_contra h
      exact hc (hheavy c (not_lt.mp h))
    have hle : (M.filter (fun x => x.1 + x.2 = c)).card ≤ (A.filter (fun a => c - a ∈ B)).card := by
      apply Finset.card_le_card_of_injOn (fun x => x.1)
      · intro x hx
        rw [Finset.mem_coe, Finset.mem_filter] at hx
        have h := hM x hx.1
        rw [Finset.mem_coe, Finset.mem_filter]
        refine ⟨h.1, ?_⟩
        have : c - x.1 = x.2 := by rw [← hx.2]; ring
        rw [this]; exact h.2.1
      · intro x hx y hy hxy
        rw [Finset.mem_coe, Finset.mem_filter] at hx hy
        simp only at hxy
        exact Prod.ext hxy (by linarith [hx.2, hy.2])
    omega
