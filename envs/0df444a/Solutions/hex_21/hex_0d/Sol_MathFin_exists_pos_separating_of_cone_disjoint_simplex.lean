-- Prove2me | solution 1 for MathFin.exists_pos_separating_of_cone_disjoint_simplex
-- status  : ACCEPTED   (prove)
-- author  : @raphaelrrcoelho
-- created : 2026-12-01T12:06:42.758171+00:00
-- url     : https://prove2.me/submissions/684e3ff1-4cc1-4eae-941c-e7081588a4e0

/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
-- Adapted from https://github.com/formal-applied-math/formal-mathfin/blob/f8477b531700eee29b1f16cc1922bed3bd6b447c/MathFin/Pricing/Duality/ConvexDuality.lean#L102-L133
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

lemma functional_eq_sum_single {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : StrongDual ℝ (ι → ℝ)) (w : ι → ℝ) :
    f w = ∑ i, w i * f (Pi.single i 1) := by
  have hwsum : w = ∑ i, w i • Pi.single i (1 : ℝ) := by
    funext j; rw [Finset.sum_apply]
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single j]
    · rw [Pi.single_eq_same, mul_one]
    · intro b _ hb; rw [Pi.single_eq_of_ne (Ne.symm hb), mul_zero]
    · intro h; exact absurd (Finset.mem_univ j) h
  conv_lhs => rw [hwsum]
  rw [map_sum]; exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, smul_eq_mul]

lemma functional_nonneg_on_cone {ι : Type*} {C : Set (ι → ℝ)}
    (hCcone : ∀ ⦃x⦄, x ∈ C → ∀ ⦃c : ℝ⦄, 0 ≤ c → c • x ∈ C)
    {f : StrongDual ℝ (ι → ℝ)} {u : ℝ} (hu : u < 0) (hlb : ∀ y ∈ C, u < f y) :
    ∀ c ∈ C, 0 ≤ f c := by
  intro c hc
  by_contra hlt
  rw [not_le] at hlt
  have hfcne : f c ≠ 0 := ne_of_lt hlt
  have ht : 0 ≤ (u - 1) / f c := by
    rw [div_nonneg_iff]; right; exact ⟨by linarith, le_of_lt hlt⟩
  have hmem : ((u - 1) / f c) • c ∈ C := hCcone hc ht
  have hval : f (((u - 1) / f c) • c) = u - 1 := by rw [map_smul, smul_eq_mul]; field_simp
  have hlt2 := hlb _ hmem; rw [hval] at hlt2; linarith

theorem solution
    {ι : Type*} [Fintype ι]
    (C : Set (ι → ℝ)) (hCconv : Convex ℝ C) (hCclosed : IsClosed C)
    (hCcone : ∀ ⦃x⦄, x ∈ C → ∀ ⦃c : ℝ⦄, 0 ≤ c → c • x ∈ C)
    (hdisj : ∀ v : ι → ℝ, (∀ i, 0 ≤ v i) → ∑ i, v i = 1 → v ∉ C) :
    ∃ q : ι → ℝ, (∀ i, 0 < q i) ∧ ∀ v ∈ C, ∑ i, q i * v i ≤ 0 := by
  classical
  rcases C.eq_empty_or_nonempty with hCempty | hCne
  · exact ⟨fun _ ↦ 1, fun _ ↦ one_pos, fun w hw ↦ by rw [hCempty] at hw; simp at hw⟩
  obtain ⟨x₀, hx₀⟩ := hCne
  have h0C : (0 : ι → ℝ) ∈ C := by simpa using hCcone hx₀ (le_refl (0 : ℝ))
  have hsep : Disjoint (stdSimplex ℝ ι) C :=
    Set.disjoint_left.2 (by intro x hx; exact hdisj x hx.1 hx.2)
  obtain ⟨f, u, v, hfu, huv, hfv⟩ := geometric_hahn_banach_compact_closed
    (convex_stdSimplex ℝ ι) (isCompact_stdSimplex ℝ ι) hCconv hCclosed hsep
  have hv_neg : v < 0 := by have h0 := hfv 0 h0C; rwa [map_zero] at h0
  have hfC_nonneg : ∀ c ∈ C, 0 ≤ f c := functional_nonneg_on_cone hCcone hv_neg hfv
  have hsingle_mem (i : ι) : Pi.single i (1 : ℝ) ∈ stdSimplex ℝ ι :=
    single_mem_stdSimplex ℝ i
  have hsingle_neg : ∀ i, f (Pi.single i (1 : ℝ)) < 0 := fun i ↦ by
    have := hfu _ (hsingle_mem i); linarith
  refine ⟨fun i ↦ - f (Pi.single i 1), fun i ↦ by have := hsingle_neg i; linarith, fun w hw ↦ ?_⟩
  calc ∑ i, (- f (Pi.single i (1 : ℝ))) * w i
      = - ∑ i, w i * f (Pi.single i 1) := by
        rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by ring
    _ = - f w := by rw [← functional_eq_sum_single f w]
    _ ≤ 0 := by have := hfC_nonneg w hw; linarith
