-- Prove2me | solution 1 for PrescAnalytics.KNN.knn_weight_sum_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T11:30:01.47719+00:00
-- url     : https://prove2.me/submissions/a1d6b810-1608-498c-abe3-8b016b90d39c

import Mathlib
import Definitions.hex_c0.hex_ca.Def_PrescAnalytics_KNN_Basic

open MeasureTheory ProbabilityTheory Filter Topology
open PrescAnalytics.KNN

namespace PrescAnalytics.KNN.Aux_knn_weight_sum_eq_one

/-- Lexicographic key of a sample point. -/
noncomputable def key {dx : ℕ} (xs : ℕ → EuclideanSpace ℝ (Fin dx)) (x : EuclideanSpace ℝ (Fin dx))
    (j : ℕ) : ℝ ×ₗ ℕ := toLex (dist x (xs j), j)

lemma key_lt_iff {dx : ℕ} (xs : ℕ → EuclideanSpace ℝ (Fin dx)) (x : EuclideanSpace ℝ (Fin dx))
    (i j : ℕ) : key xs x j < key xs x i ↔
      (dist x (xs j) < dist x (xs i) ∨ (dist x (xs j) = dist x (xs i) ∧ j < i)) := by
  simp [key, Prod.Lex.toLex_lt_toLex]

lemma key_injective {dx : ℕ} (xs : ℕ → EuclideanSpace ℝ (Fin dx)) (x : EuclideanSpace ℝ (Fin dx)) :
    Function.Injective (key xs x) := by
  intro i j h
  simp only [key, EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq] at h
  exact h.2

lemma knnRank_eq {dx : ℕ} (xs : ℕ → EuclideanSpace ℝ (Fin dx)) (x : EuclideanSpace ℝ (Fin dx))
    (N i : ℕ) : knnRank xs x N i = ((Finset.range N).filter fun j => key xs x j < key xs x i).card := by
  unfold knnRank
  congr 1
  ext j
  simp [key_lt_iff]

lemma knnRank_lt_of_key_lt {dx : ℕ} (xs : ℕ → EuclideanSpace ℝ (Fin dx))
    (x : EuclideanSpace ℝ (Fin dx)) (N i i' : ℕ) (hi : i < N) (h : key xs x i < key xs x i') :
    knnRank xs x N i < knnRank xs x N i' := by
  rw [knnRank_eq, knnRank_eq]
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · refine ⟨i, ?_, ?_⟩
    · simp [Finset.mem_filter, hi, h]
    · simp
  · intro j hj
    simp only [Finset.mem_filter] at hj ⊢
    exact ⟨hj.1, hj.2.trans h⟩

lemma knnRank_lt {dx : ℕ} (xs : ℕ → EuclideanSpace ℝ (Fin dx)) (x : EuclideanSpace ℝ (Fin dx))
    (N i : ℕ) (hi : i < N) : knnRank xs x N i < N := by
  rw [knnRank_eq]
  calc ((Finset.range N).filter fun j => key xs x j < key xs x i).card
      < (Finset.range N).card := by
        apply Finset.card_lt_card
        rw [Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)]
        exact ⟨i, by simpa using hi, by simp⟩
    _ = N := Finset.card_range N

lemma knnRank_injOn {dx : ℕ} (xs : ℕ → EuclideanSpace ℝ (Fin dx)) (x : EuclideanSpace ℝ (Fin dx))
    (N : ℕ) : Set.InjOn (knnRank xs x N) (Finset.range N : Set ℕ) := by
  intro i hi i' hi' h
  simp only [Finset.coe_range, Set.mem_Iio] at hi hi'
  by_contra hne
  rcases lt_trichotomy (key xs x i) (key xs x i') with hlt | heq | hgt
  · exact (knnRank_lt_of_key_lt xs x N i i' hi hlt).ne h
  · exact hne (key_injective xs x heq)
  · exact (knnRank_lt_of_key_lt xs x N i' i hi' hgt).ne h.symm

/-- The number of indices `i < N` with neighbour rank `< k` is `min k N`. -/
lemma card_knnRank_lt {dx : ℕ} (xs : ℕ → EuclideanSpace ℝ (Fin dx))
    (x : EuclideanSpace ℝ (Fin dx)) (N k : ℕ) :
    ((Finset.range N).filter fun i => knnRank xs x N i < k).card = min k N := by
  have himg : (Finset.range N).image (knnRank xs x N) = Finset.range N := by
    apply Finset.eq_of_subset_of_card_le
    · intro m hm
      simp only [Finset.mem_image, Finset.mem_range] at hm ⊢
      obtain ⟨i, hi, rfl⟩ := hm
      exact knnRank_lt xs x N i hi
    · rw [Finset.card_image_of_injOn (knnRank_injOn xs x N)]
  have h1 : ((Finset.range N).filter fun i => knnRank xs x N i < k).card
      = (((Finset.range N).filter fun i => knnRank xs x N i < k).image (knnRank xs x N)).card := by
    rw [Finset.card_image_of_injOn]
    exact (knnRank_injOn xs x N).mono (by
      intro i hi
      simp only [Finset.coe_filter, Finset.coe_range, Set.mem_Iio] at hi ⊢
      simpa using hi.1)
  rw [h1, ← Finset.filter_image (p := fun m => m < k), himg]
  have : (Finset.range N).filter (fun m => m < k) = Finset.range (min k N) := by
    ext m; simp [Finset.mem_filter]; omega
  rw [this, Finset.card_range]

end PrescAnalytics.KNN.Aux_knn_weight_sum_eq_one

open PrescAnalytics.KNN.Aux_knn_weight_sum_eq_one in
theorem solution {dx : ℕ} (C δ : ℝ) (hC : 0 < C)
    (xs : ℕ → EuclideanSpace ℝ (Fin dx)) (x : EuclideanSpace ℝ (Fin dx)) (N : ℕ) (hN : 2 ≤ N) :
    ∑ i ∈ Finset.range N, knnWeight C δ xs x N i = 1 := by
  set k := kSeq C δ N with hk
  have hk1 : 1 ≤ k := by
    rw [hk, kSeq]
    apply le_min
    · rw [Nat.one_le_ceil_iff]
      have : (0 : ℝ) < (N : ℝ) ^ δ := Real.rpow_pos_of_pos (by exact_mod_cast (by omega : 0 < N)) δ
      positivity
    · omega
  have hkN : k ≤ N := by
    rw [hk, kSeq]; exact (min_le_right _ _).trans (by omega)
  have hsum : ∑ i ∈ Finset.range N, knnWeight C δ xs x N i
      = ∑ i ∈ (Finset.range N).filter (fun i => knnRank xs x N i < k), (k : ℝ)⁻¹ := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i hi
    simp only [knnWeight, knnWeightK, IsKNN, ← hk]
    simp only [Finset.mem_range] at hi
    by_cases h : knnRank xs x N i < k <;> simp [h, hi]
  rw [hsum, Finset.sum_const, card_knnRank_lt, min_eq_left hkN, nsmul_eq_mul]
  have : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  field_simp
