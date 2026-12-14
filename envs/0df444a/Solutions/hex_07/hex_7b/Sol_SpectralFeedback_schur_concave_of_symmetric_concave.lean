-- Prove2me | solution 1 for SpectralFeedback.schur_concave_of_symmetric_concave
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T16:22:56.651553+00:00
-- url     : https://prove2.me/submissions/c3a6ca83-6ef3-4329-956e-2da27ae24fcc

import Mathlib
import Definitions.hex_a1.hex_2d.Def_SpectralFeedback_rewardSet
import Definitions.hex_3f.hex_25.Def_RetailVariety_Fashion_Majorization

open SpectralFeedback

namespace P2M_077bb2ba

open Finset

/-- Abel summation inequality. -/
lemma abel_le (n : ℕ) (B D : ℕ → ℝ)
    (hB : ∀ i, i + 1 < n → B i ≤ B (i + 1))
    (hP : ∀ k, 1 ≤ k → k < n → 0 ≤ ∑ j ∈ range k, D j)
    (htot : ∑ j ∈ range n, D j = 0) :
    ∑ j ∈ range n, B j * D j ≤ 0 := by
  have h := Finset.sum_range_by_parts B D n
  simp only [smul_eq_mul] at h
  rw [h, htot, mul_zero, zero_sub, neg_nonpos]
  apply Finset.sum_nonneg
  intro i hi
  rw [Finset.mem_range] at hi
  apply mul_nonneg
  · linarith [hB i (by omega)]
  · exact hP (i+1) (by omega) (by omega)

lemma partial_sum_eq {n : ℕ} (f : Fin n → ℝ) (k : ℕ) (hk : k ≤ n) :
    ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < k), f i =
      ∑ j ∈ range k, (if h : j < n then f ⟨j, h⟩ else 0) := by
  rw [Finset.sum_filter]
  rw [show (∑ i : Fin n, if (i:ℕ) < k then f i else 0) = ∑ i : Fin n,
      (fun j : ℕ => if j < k then (if h : j < n then f ⟨j, h⟩ else 0) else 0) (i : ℕ) from ?_]
  · rw [Fin.sum_univ_eq_sum_range
      (fun j : ℕ => if j < k then (if h : j < n then f ⟨j, h⟩ else 0) else 0) n]
    rw [← Finset.sum_filter]
    congr 1
    ext j; simp; omega
  · apply Finset.sum_congr rfl; intro i _; simp [i.isLt]

lemma mem_convexHull_of_majorized {n : ℕ} (x y : Fin n → ℝ)
    (hxy : RetailVariety.Fashion.Majorized x y) :
    x ∈ convexHull ℝ (Set.range fun σ : Equiv.Perm (Fin n) => y ∘ σ) := by
  by_contra hx
  have hconv : Convex ℝ (convexHull ℝ (Set.range fun σ : Equiv.Perm (Fin n) => y ∘ σ)) :=
    convex_convexHull ℝ _
  have hclosed : IsClosed (convexHull ℝ (Set.range fun σ : Equiv.Perm (Fin n) => y ∘ σ)) :=
    (Set.finite_range _).isClosed_convexHull ℝ
  obtain ⟨f, u, hfx, hfb⟩ := geometric_hahn_banach_point_closed hconv hclosed hx
  have hrep : ∀ v : Fin n → ℝ, f v = ∑ i, f (Pi.single i 1) * v i := by
    intro v
    conv_lhs => rw [← Finset.univ_sum_single v]
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [show (Pi.single i (v i) : Fin n → ℝ) = v i • Pi.single i 1 by
      ext j; by_cases h : j = i <;> simp [h]]
    rw [map_smul, smul_eq_mul, mul_comm]
  set a : Fin n → ℝ := fun i => f (Pi.single i 1) with ha
  obtain ⟨σx, σy, hxa, hya, hsum, hpart⟩ := hxy
  set τ := Tuple.sort a with hτ
  have hτm : Monotone (a ∘ τ) := Tuple.monotone_sort a
  set σ : Equiv.Perm (Fin n) := σy * τ⁻¹ with hσ
  have h1 : f (y ∘ σ) = ∑ j, a (τ j) * y (σy j) := by
    rw [hrep]
    rw [← Equiv.sum_comp τ]
    apply Finset.sum_congr rfl
    intro j _
    simp [σ, a, Function.comp]
  have h2 : ∑ j, a (τ j) * x (σx j) ≤ f x := by
    have hanti : Antivary (a ∘ τ) (x ∘ σx) := hτm.antivary hxa
    have := hanti.sum_mul_le_sum_mul_comp_perm (σ := σx⁻¹ * τ)
    have e : f x = ∑ j, (a ∘ τ) j * (x ∘ σx) ((σx⁻¹ * τ) j) := by
      rw [hrep, ← Equiv.sum_comp τ (fun i => f (Pi.single i 1) * x i)]
      apply Finset.sum_congr rfl
      intro j _
      simp [a, Function.comp]
    rw [e]
    exact this
  have h3 : ∑ j, a (τ j) * y (σy j) ≤ ∑ j, a (τ j) * x (σx j) := by
    set B : ℕ → ℝ := fun j => if h : j < n then a (τ ⟨j, h⟩) else 0 with hB
    set X' : ℕ → ℝ := fun j => if h : j < n then x (σx ⟨j, h⟩) else 0 with hX'
    set Y' : ℕ → ℝ := fun j => if h : j < n then y (σy ⟨j, h⟩) else 0 with hY'
    have key := abel_le n B (fun j => Y' j - X' j) ?_ ?_ ?_
    · have e : ∑ j, a (τ j) * y (σy j) - ∑ j, a (τ j) * x (σx j) =
          ∑ j ∈ range n, B j * (Y' j - X' j) := by
        rw [← Finset.sum_sub_distrib, ← Fin.sum_univ_eq_sum_range (fun j => B j * (Y' j - X' j)) n]
        apply Finset.sum_congr rfl
        intro j _
        simp [B, X', Y', j.isLt]
        ring
      linarith
    · intro i hi
      simp only [B, dif_pos (show i < n by omega), dif_pos hi]
      apply hτm
      simp [Fin.le_def]
    · intro k hk1 hkn
      rw [Finset.sum_sub_distrib, sub_nonneg]
      have := hpart k hk1 hkn
      rw [partial_sum_eq (fun i => x (σx i)) k hkn.le,
        partial_sum_eq (fun i => y (σy i)) k hkn.le] at this
      exact this
    · rw [Finset.sum_sub_distrib, sub_eq_zero]
      rw [← Fin.sum_univ_eq_sum_range Y' n, ← Fin.sum_univ_eq_sum_range X' n]
      simp only [X', Y', Fin.is_lt, dif_pos, Fin.eta]
      exact hsum.symm
  have hb : y ∘ σ ∈ convexHull ℝ (Set.range fun σ : Equiv.Perm (Fin n) => y ∘ σ) :=
    subset_convexHull ℝ _ ⟨σ, rfl⟩
  have := hfb _ hb
  linarith

end P2M_077bb2ba

theorem solution (s : ℕ) (hs : 1 ≤ s) (F : (Fin s → ℝ) → ℝ)
    (hsym : ∀ σ : Equiv.Perm (Fin s), ∀ x ∈ orthant s, F (x ∘ σ) = F x)
    (hconc : ConcaveOn ℝ (orthant s) F)
    (x y : Fin s → ℝ) (hy : y ∈ orthant s) (hxy : RetailVariety.Fashion.Majorized x y) :
    F y ≤ F x := by
  have hmem := P2M_077bb2ba.mem_convexHull_of_majorized x y hxy
  have hsub : Set.range (fun σ : Equiv.Perm (Fin s) => y ∘ σ) ⊆ orthant s := by
    rintro _ ⟨σ, rfl⟩
    intro i
    exact hy (σ i)
  obtain ⟨z, ⟨σ, rfl⟩, hz⟩ := hconc.exists_le_of_mem_convexHull hsub hmem
  rw [hsym σ y hy] at hz
  exact hz
