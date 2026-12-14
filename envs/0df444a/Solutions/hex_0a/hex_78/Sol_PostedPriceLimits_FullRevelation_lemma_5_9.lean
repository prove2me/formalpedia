-- Prove2me | solution 1 for PostedPriceLimits.FullRevelation.lemma_5_9
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T13:13:55.588552+00:00
-- url     : https://prove2.me/submissions/7ca80f12-09d8-4b1c-b5e6-f5bacb443f6c

import Mathlib
import Definitions.hex_b0.hex_d6.Def_PostedPriceLimits_FullRevelation_Construction
import Definitions.hex_8c.hex_6b.Def_PostedPriceLimits_FullRevelation_Analysis

open scoped ENNReal
open PostedPriceLimits.FullRevelation

private lemma sq_error_cell {ι : Type} (s : Finset ι) (a : ℝ) (b : ι → ℝ) :
    ∑ x ∈ s, (a - b x) ^ 2 =
      ∑ x ∈ s, ((a - avg s b) ^ 2 + (avg s b - b x) ^ 2) := by
  have centered : ∑ x ∈ s, (avg s b - b x) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, avg]
    by_cases hs : s.card = 0
    · simp [Finset.card_eq_zero.mp hs]
    · rw [if_neg hs, mul_div_cancel₀ _ (by exact_mod_cast hs), sub_self]
  calc
    _ = ∑ x ∈ s, (((a - avg s b) ^ 2 + (avg s b - b x) ^ 2) +
          2 * (a - avg s b) * (avg s b - b x)) := by
      refine Finset.sum_congr rfl fun x _ => ?_
      ring
    _ = _ := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, centered, mul_zero, add_zero]

private lemma sq_error_partition {ι : Type} [Fintype ι] [DecidableEq ι]
    (c : ι → Finset ι) (hc : ∀ x y, y ∈ c x ↔ c y = c x)
    (a b : ι → ℝ) (ha : ∀ x y, y ∈ c x → a y = a x) :
    ∑ x, (a x - b x) ^ 2 =
      ∑ x, ((a x - avg (c x) b) ^ 2 + (avg (c x) b - b x) ^ 2) := by
  have hm : ∀ x ∈ Finset.univ, c x ∈ Finset.univ.image c :=
    fun _ hx => Finset.mem_image_of_mem c hx
  rw [← Finset.sum_fiberwise_of_maps_to hm, ← Finset.sum_fiberwise_of_maps_to hm]
  apply Finset.sum_congr rfl
  intro s hs
  obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hs
  have fiber : Finset.univ.filter (fun y => c y = c x) = c x := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hc x y]
  rw [fiber]
  calc
    _ = ∑ y ∈ c x, (a x - b y) ^ 2 := by
      refine Finset.sum_congr rfl fun y hy => ?_
      rw [ha x y hy]
    _ = _ := by
      rw [sq_error_cell]
      refine Finset.sum_congr rfl fun y hy => ?_
      rw [ha x y hy, (hc x y).mp hy]

theorem solution (n : ℕ) (ω : Latent n) (t : Fin n) (L : Finset (Fin (poolSize n)))
    (p : Fin (blockSize n) → ℝ≥0∞) (A : ℕ → Fin (blockSize n) → ℝ)
    (hA : ∀ k ∈ rankRange (kappa n), ∀ x, A k x ∈ Set.Icc (0 : ℝ) 1)
    (hAmeas : ∀ k ∈ rankRange (kappa n), IsCellMeasurable ω t L (A k)) :
    avgRK n (fun k x => (A k x - affordFn n p k x) ^ 2) =
      avgRK n (fun k x => (A k x - proj ω t L (affordFn n p) k x) ^ 2) +
        avgRK n (fun k x => (proj ω t L (affordFn n p) k x - affordFn n p k x) ^ 2) := by
  clear hA -- The identity only needs constancy on cells.
  have hc : ∀ x y, y ∈ cell ω t L x ↔ cell ω t L y = cell ω t L x := by
    intro x y
    constructor
    · intro hy
      have h := (Finset.mem_filter.mp hy).2
      ext z
      simp only [cell, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun hz γ hγ => (hz γ hγ).trans (h γ hγ),
        fun hz γ hγ => (hz γ hγ).trans (h γ hγ).symm⟩
    · intro he
      rw [← he]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ _ => rfl⟩
  unfold avgRK avg
  split
  · exact (zero_add _).symm
  · rw [← add_div, ← Finset.sum_add_distrib, Finset.sum_product, Finset.sum_product]
    congr 1
    refine Finset.sum_congr rfl fun k hk => ?_
    exact sq_error_partition (cell ω t L) hc (A k) (affordFn n p k) (hAmeas k hk)
