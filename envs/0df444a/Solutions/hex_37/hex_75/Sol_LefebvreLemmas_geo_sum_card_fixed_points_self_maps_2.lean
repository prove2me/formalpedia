-- Prove2me | solution 2 for LefebvreLemmas.geo_sum_card_fixed_points_self_maps
-- status  : ACCEPTED   (prove)
-- author  : @Secousses
-- created : 2026-12-04T08:50:23.951939+00:00
-- url     : https://prove2.me/submissions/3a4fff18-3675-4450-bbb8-82f014c52720

import Mathlib

set_option autoImplicit false

theorem solution (n : ℕ) (hn : 0 < n) :
    ∑ f : Fin n → Fin n, (Finset.univ.filter (fun i => f i = i)).card = n ^ n := by
  have hi : ∀ i : Fin n,
      (Finset.univ.filter (fun f : Fin n → Fin n => f i = i)).card = n ^ (n - 1) := by
    intro i
    have : Finset.univ.filter (fun f : Fin n → Fin n => f i = i) =
        Fintype.piFinset (fun j => if j = i then {i} else Finset.univ) := by
      ext f
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset]
      constructor
      · intro h j
        split_ifs with hj
        · subst hj; simp [h]
        · simp
      · intro h
        simpa using h i
    rw [this, Fintype.card_piFinset]
    rw [Finset.prod_congr rfl (fun j _ => (apply_ite Finset.card (j = i) {i} Finset.univ)),
      Finset.prod_ite]
    simp [Finset.filter_ne', Finset.card_erase_of_mem]
  simp_rw [Finset.card_filter]
  rw [Finset.sum_comm]
  simp_rw [← Finset.card_filter, hi]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, ← pow_succ',
    Nat.sub_add_cancel hn]
