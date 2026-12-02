-- Prove2me | solution 1 for MathFin.exists_separating_of_not_mem_cone
-- status  : ACCEPTED   (prove)
-- author  : @raphaelrrcoelho
-- created : 2026-12-01T12:00:07.191865+00:00
-- url     : https://prove2.me/submissions/227ba7d6-3455-4500-ba04-e13545ea9b37

/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
-- Adapted from https://github.com/formal-applied-math/formal-mathfin/blob/f8477b531700eee29b1f16cc1922bed3bd6b447c/MathFin/Pricing/Duality/ConvexDuality.lean#L141-L159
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
    {ι : Type*} [Fintype ι] (C : Set (ι → ℝ))
    (hCconv : Convex ℝ C) (hCclosed : IsClosed C)
    (hCcone : ∀ ⦃x⦄, x ∈ C → ∀ ⦃c : ℝ⦄, 0 ≤ c → c • x ∈ C)
    (h0 : (0 : ι → ℝ) ∈ C) {x₀ : ι → ℝ} (hx₀ : x₀ ∉ C) :
    ∃ p : ι → ℝ, (∀ v ∈ C, ∑ i, p i * v i ≤ 0) ∧ 0 < ∑ i, p i * x₀ i := by
  classical
  obtain ⟨f, u, hfx₀, hfC⟩ := geometric_hahn_banach_point_closed hCconv hCclosed hx₀
  have hu_neg : u < 0 := by have h0' := hfC 0 h0; rwa [map_zero] at h0'
  have hfC_nonneg : ∀ c ∈ C, 0 ≤ f c := functional_nonneg_on_cone hCcone hu_neg hfC
  refine ⟨fun i ↦ - f (Pi.single i 1), fun v hv ↦ ?_, ?_⟩
  · have hsum : ∑ i, (- f (Pi.single i (1 : ℝ))) * v i = - f v := by
      rw [functional_eq_sum_single f v, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hsum]; have := hfC_nonneg v hv; linarith
  · have hsum : ∑ i, (- f (Pi.single i (1 : ℝ))) * x₀ i = - f x₀ := by
      rw [functional_eq_sum_single f x₀, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hsum]; linarith
