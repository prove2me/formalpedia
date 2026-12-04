-- Prove2me | solution 1 for LefebvreLemmas.geo_sum_card_fixed_points_perm
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T08:48:59.281488+00:00
-- url     : https://prove2.me/submissions/74c72ea9-87dc-4265-bcfa-9fe33b33f3d0

import Mathlib

set_option autoImplicit false
theorem solution (n : ℕ) (hn : 0 < n) :
    ∑ σ : Equiv.Perm (Fin n), (Finset.univ.filter (fun i => σ i = i)).card = n.factorial := by
  classical
  have count (i : Fin n) : (Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => σ i = i)).card = (n-1).factorial := by
    have he : Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => σ i = i) = permsOfFinset (Finset.univ.erase i) := by
      ext σ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_perms_of_finset_iff, Finset.mem_erase, and_true]
      constructor
      · intro hi x hx heq
        subst x
        exact hx hi
      · intro h
        by_contra hne
        exact h hne rfl
    rw [he, card_perms_of_finset]
    simp
  simp_rw [Finset.card_filter]
  rw [Finset.sum_comm]
  simp_rw [← Finset.card_filter, count]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  simp [Nat.factorial_succ]
