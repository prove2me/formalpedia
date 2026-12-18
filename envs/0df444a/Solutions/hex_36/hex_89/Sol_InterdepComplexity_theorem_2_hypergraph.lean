-- Prove2me | solution 1 for InterdepComplexity.theorem_2_hypergraph
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T04:51:25.024803+00:00
-- url     : https://prove2.me/submissions/63184fcb-870e-46ce-8c8a-70a039d4cda1

import Mathlib
import Definitions.hex_cf.hex_11.Def_InterdepComplexity_Model
import Definitions.hex_d7.hex_38.Def_InterdepComplexity_Reformulations

namespace InterdepComplexity.T2H
open InterdepComplexity

variable {n : ℕ}

theorem card_others (i : Fin n) : Fintype.card (Others n 2 i) = 2 ^ (n - 1) := by
  rw [Fintype.card_fun, Fintype.card_fin]
  congr 1
  rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]

theorem card_le_two (ρ : Fin n → Profile n 2 → ℝ) (σ : SignalOrders n 2) (α : ℝ) :
    ∀ e ∈ detHyperedges ρ σ α, e.card ≤ 2 := by
  rintro e ⟨i, ⟨S, r, -, rfl⟩, -⟩
  exact Finset.card_image_le.trans (by simpa using Finset.card_le_univ S)

theorem count (ρ : Fin n → Profile n 2 → ℝ) (σ : SignalOrders n 2) (α : ℝ) :
    {e | e ∈ detHyperedges ρ σ α ∧ e.Nonempty}.ncard ≤ n * 3 * 2 ^ (n - 1) := by
  classical
  let D := Σ i : Fin n, Others n 2 i × {S : Finset (Fin 2) // S.Nonempty}
  let g : D → Finset (Profile n 2) := fun d => d.2.2.1.image (fun t => join d.1 t d.2.1)
  have hsub : {e | e ∈ detHyperedges ρ σ α ∧ e.Nonempty} ⊆ ((Finset.univ : Finset D).image g : Set _) := by
    rintro e ⟨⟨i, ⟨S, r, -, rfl⟩, -⟩, hne⟩
    have hS : S.Nonempty := by
      obtain ⟨x, hx⟩ := hne
      obtain ⟨t, ht, -⟩ := Finset.mem_image.mp hx
      exact ⟨t, ht⟩
    simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range]
    exact ⟨⟨i, r, ⟨S, hS⟩⟩, rfl⟩
  calc {e | e ∈ detHyperedges ρ σ α ∧ e.Nonempty}.ncard
      ≤ (((Finset.univ : Finset D).image g : Finset _) : Set _).ncard :=
        Set.ncard_le_ncard hsub (Finset.finite_toSet _)
    _ = ((Finset.univ : Finset D).image g).card := Set.ncard_coe_finset _
    _ ≤ (Finset.univ : Finset D).card := Finset.card_image_le
    _ = n * 3 * 2 ^ (n - 1) := by
        rw [Finset.card_univ, Fintype.card_sigma]
        have h3 : Fintype.card {S : Finset (Fin 2) // S.Nonempty} = 3 := by decide
        simp only [Fintype.card_prod, card_others, h3, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, smul_eq_mul]
        ring

theorem rev_of_ne {t t' : Fin 2} (h : t ≠ t') : t' = Fin.rev t := by
  revert t t'; decide

theorem pair_has_single (ρ : Fin n → Profile n 2 → ℝ) (σ : SignalOrders n 2)
    (hasym : ∀ i r t t', σ i r t t' → ¬ σ i r t' t) (α : ℝ) :
    ∀ e ∈ detHyperedges ρ σ α, e.card = 2 → ∃ s ∈ e, {s} ∈ detHyperedges ρ σ α := by
  classical
  rintro e ⟨i, ⟨S, r, hup, rfl⟩, hρ⟩ hcard
  -- the top signal: one not σ-below the other
  obtain ⟨t, ht⟩ : ∃ t : Fin 2, ¬ σ i r t t.rev := by
    by_contra h; push Not at h
    exact hasym _ _ _ _ (h 0) (by simpa using h 1)
  have hS : S = Finset.univ := by
    have := Finset.card_image_le (s := S) (f := fun t => join i t r)
    rw [hcard] at this
    exact Finset.eq_univ_of_card S (by simpa using le_antisymm (by simpa using Finset.card_le_univ S) this)
  refine ⟨join i t r, Finset.mem_image.mpr ⟨t, by simp [hS], rfl⟩, i, ⟨{t}, r, ?_, by simp⟩, ?_⟩
  · intro a b hab ha
    rw [Finset.mem_singleton] at ha ⊢
    subst ha
    by_contra hb
    exact ht (rev_of_ne (Ne.symm hb) ▸ hab)
  · intro s hs
    rw [Finset.mem_singleton] at hs
    subst hs
    exact hρ _ (Finset.mem_image.mpr ⟨t, by simp [hS], rfl⟩)

theorem main (ρ : Fin n → Profile n 2 → ℝ) (σ : SignalOrders n 2)
    (hasym : ∀ i r t t', σ i r t t' → ¬ σ i r t' t) (α : ℝ) :
    (∀ e ∈ detHyperedges ρ σ α, e.card ≤ 2) ∧
      {e | e ∈ detHyperedges ρ σ α ∧ e.Nonempty}.ncard ≤ n * 3 * 2 ^ (n - 1) ∧
      ∀ e ∈ detHyperedges ρ σ α, e.card = 2 → ∃ s ∈ e, {s} ∈ detHyperedges ρ σ α :=
  ⟨card_le_two ρ σ α, count ρ σ α, pair_has_single ρ σ hasym α⟩

end InterdepComplexity.T2H

open InterdepComplexity in
theorem solution {n : ℕ} (ρ : Fin n → Profile n 2 → ℝ) (σ : SignalOrders n 2)
    (hasym : ∀ i r t t', σ i r t t' → ¬ σ i r t' t) (α : ℝ) :
    (∀ e ∈ detHyperedges ρ σ α, e.card ≤ 2) ∧
      {e | e ∈ detHyperedges ρ σ α ∧ e.Nonempty}.ncard ≤ n * 3 * 2 ^ (n - 1) ∧
      ∀ e ∈ detHyperedges ρ σ α, e.card = 2 → ∃ s ∈ e, {s} ∈ detHyperedges ρ σ α :=
  InterdepComplexity.T2H.main ρ σ hasym α
