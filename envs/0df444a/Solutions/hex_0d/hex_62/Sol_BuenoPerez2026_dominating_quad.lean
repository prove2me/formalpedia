-- Prove2me | solution 1 for BuenoPerez2026.dominating_quad
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-14T03:11:05.518535+00:00
-- url     : https://prove2.me/submissions/5dfea1a3-569e-49ec-9584-12005f3c54b4

import Definitions.hex_ae.hex_11.Def_BuenoPerez2026_Defs
import Mathlib
open BuenoPerez2026

open Matrix

theorem solution {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] {a b : Fin n}
    (h : IsDominatingEdge G a b) (x : Fin n → ℝ) (ha : x a = 0) (hb : x b = 0) :
    x ⬝ᵥ x ≤ x ⬝ᵥ (G.lapMatrix ℝ *ᵥ x) := by
  have hq := G.lapMatrix_toLinearMap₂' ℝ x
  rw [Matrix.toLinearMap₂'_apply'] at hq
  obtain ⟨f, hf⟩ : ∃ f : Fin n → Fin n → ℝ, f = fun i j => if G.Adj i j then (x i - x j)^2 else 0 :=
    ⟨_, rfl⟩
  have hS : (∑ i, ∑ j, if G.Adj i j then (x i - x j) ^ 2 else 0) = ∑ i, ∑ j, f i j := by simp [hf]
  rw [hS] at hq
  rw [hq]
  have hab : a ≠ b := G.ne_of_adj h.1
  have f0 : ∀ i j, 0 ≤ f i j := fun i j => by
    rw [hf]; dsimp only; split_ifs <;> positivity
  have fsymm : ∀ i j, f i j = f j i := fun i j => by
    rw [hf]; dsimp only
    by_cases hij : G.Adj i j
    · simp [hij, hij.symm]; ring
    · have hji : ¬ G.Adj j i := fun h' => hij h'.symm
      simp [hij, hji]
  have fa : ∀ j, f a j = if G.Adj a j then x j ^ 2 else 0 := fun j => by rw [hf]; simp [ha]
  have g0 : ∀ i, x i * x i ≤ f i a + f i b := fun i => by
    by_cases hia : i = a
    · rw [hia, ha]; nlinarith [f0 a a, f0 a b]
    by_cases hib : i = b
    · rw [hib, hb]; nlinarith [f0 b a, f0 b b]
    rcases h.2 i hia hib with h1 | h1
    · have : f i a = x i * x i := by rw [hf]; simp [h1, ha]; ring
      linarith [f0 i b]
    · have : f i b = x i * x i := by rw [hf]; simp [h1, hb]; ring
      linarith [f0 i a]
  have gaa : f a a + f a b = 0 := by rw [hf]; simp [ha, hb]
  have gbb : f b a + f b b = 0 := by rw [hf]; simp [ha, hb]
  have hR : ∀ i, (f i a + f i b) + ((if i = a then ∑ j, f a j else 0) + (if i = b then ∑ j, f b j else 0))
      ≤ ∑ j, f i j := fun i => by
    by_cases hia : i = a
    · rw [hia]; simp [hab, gaa]
    by_cases hib : i = b
    · rw [hib]; simp [hab.symm, gbb]
    simp only [hia, hib, if_false, add_zero]
    have := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ {a, b})
      (fun j _ _ => f0 i j)
    rwa [Finset.sum_pair hab] at this
  have h1 := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hR i)
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true] at h1
  have hT : ∑ j, f a j + ∑ j, f b j = ∑ i, (f i a + f i b) := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl (fun j _ => by rw [fsymm a j, fsymm b j])
  have h2 := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => g0 i)
  rw [Finset.sum_add_distrib] at hT h2
  simp only [dotProduct]
  linarith


