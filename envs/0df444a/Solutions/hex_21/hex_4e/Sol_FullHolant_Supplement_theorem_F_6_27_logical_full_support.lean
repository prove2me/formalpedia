-- Prove2me | solution 1 for FullHolant.Supplement.theorem_F_6_27_logical_full_support
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T15:29:29.998251+00:00
-- url     : https://prove2.me/submissions/9c29ad32-90e5-4445-a370-69a157f94fcc

import Mathlib

set_option autoImplicit false

theorem solution {r : ℕ} (hr : 3 ≤ r) (h : (Fin r → Bool) → ℂ) :
    (∀ i j : Fin r, i ≠ j →
      (Finset.univ.filter fun t : Fin r → Bool => t i = t j).card = 2 ^ (r - 1)) ∧
    (∀ t : Fin r → Bool, ∃ i j : Fin r, i ≠ j ∧ t i = t j) ∧
    ((∀ i j : Fin r, i ≠ j →
        2 ^ (r - 1) ≤ (Finset.univ.filter fun t : Fin r → Bool => t i = t j ∧ h t ≠ 0).card) →
      ∀ t, h t ≠ 0) := by
  have hcard : ∀ i j : Fin r, i ≠ j →
      (Finset.univ.filter fun t : Fin r → Bool => t i = t j).card = 2 ^ (r - 1) := by
    intro i j hij
    set C := Finset.univ.filter fun t : Fin r → Bool => t i = t j with hC
    set D := Finset.univ.filter fun t : Fin r → Bool => ¬ t i = t j with hD
    have flip_i : ∀ t : Fin r → Bool, Function.update t j (!t j) i = t i := fun t =>
      Function.update_of_ne hij _ _
    have hCD : C.card = D.card := by
      refine Finset.card_bij' (fun t _ => Function.update t j (!t j))
        (fun t _ => Function.update t j (!t j)) ?_ ?_ ?_ ?_
      · intro t ht
        simp only [hC, hD, Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
        rw [flip_i, Function.update_self, ht]; simp
      · intro t ht
        simp only [hC, hD, Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
        rw [flip_i, Function.update_self]
        revert ht; cases t i <;> cases t j <;> simp
      · intro t _
        simp
      · intro t _
        simp
    have htot : C.card + D.card = 2 ^ r := by
      rw [hC, hD, Finset.card_filter_add_card_filter_not, Finset.card_univ,
        Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    have hp : (2 : ℕ) ^ r = 2 ^ (r - 1) * 2 := by
      rw [← pow_succ]; congr 1; omega
    omega
  have hpig : ∀ t : Fin r → Bool, ∃ i j : Fin r, i ≠ j ∧ t i = t j := by
    intro t
    have h01 : (⟨0, by omega⟩ : Fin r) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
    have h02 : (⟨0, by omega⟩ : Fin r) ≠ ⟨2, by omega⟩ := by simp [Fin.ext_iff]
    have h12 : (⟨1, by omega⟩ : Fin r) ≠ ⟨2, by omega⟩ := by simp [Fin.ext_iff]
    rcases h0 : t ⟨0, by omega⟩ <;> rcases h1 : t ⟨1, by omega⟩ <;>
      rcases h2 : t ⟨2, by omega⟩
    all_goals first
      | exact ⟨_, _, h01, h0.trans h1.symm⟩
      | exact ⟨_, _, h02, h0.trans h2.symm⟩
      | exact ⟨_, _, h12, h1.trans h2.symm⟩
  refine ⟨hcard, hpig, ?_⟩
  intro hsl t
  obtain ⟨i, j, hij, htij⟩ := hpig t
  have hsub : (Finset.univ.filter fun t : Fin r → Bool => t i = t j ∧ h t ≠ 0) ⊆
      Finset.univ.filter fun t : Fin r → Bool => t i = t j := by
    intro u hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
    exact hu.1
  have heq := Finset.eq_of_subset_of_card_le hsub (by rw [hcard i j hij]; exact hsl i j hij)
  have hmem : t ∈ Finset.univ.filter fun t : Fin r → Bool => t i = t j := by simp [htij]
  rw [← heq] at hmem
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
  exact hmem.2
