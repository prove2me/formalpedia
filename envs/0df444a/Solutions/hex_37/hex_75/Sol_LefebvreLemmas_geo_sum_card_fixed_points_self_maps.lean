-- Prove2me | solution 1 for LefebvreLemmas.geo_sum_card_fixed_points_self_maps
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T08:48:32.179066+00:00
-- url     : https://prove2.me/submissions/e2ca0f5d-69f3-469a-86ec-8c53c31e84c9

import Mathlib

set_option autoImplicit false
theorem solution (n : ℕ) (hn : 0 < n) :
    ∑ f : Fin n → Fin n, (Finset.univ.filter (fun i => f i = i)).card = n ^ n := by
  classical
  have count (i : Fin n) : (Finset.univ.filter (fun f : Fin n → Fin n => f i = i)).card = n^(n-1) := by
    simpa using Fintype.card_filter_piFinset_const_eq_of_mem (Finset.univ : Finset (Fin n)) i (Finset.mem_univ i)
  simp_rw [Finset.card_filter]
  rw [Finset.sum_comm]
  simp_rw [← Finset.card_filter, count]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  simp [pow_succ, Nat.mul_comm]
