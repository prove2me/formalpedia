-- Prove2me | solution 1 for FoundationsML.ModelSelection.measure_gt_sInf_le
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T23:13:01.853227+00:00
-- url     : https://prove2.me/submissions/d5dac056-1c0b-4f52-b368-62e647ebe56e

import Mathlib

open MeasureTheory

theorem solution {Ω ι : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (f : Ω → ℝ) (G : ι → ℝ) (U : Set ι) (hU : U.Nonempty) (δ : ENNReal)
    (h : ∀ i ∈ U, μ {ω | G i < f ω} ≤ δ) :
    μ {ω | sInf (G '' U) < f ω} ≤ δ := by
  set I := sInf (G '' U) with hI
  set Dn : ℕ → Set Ω := fun n => {ω | I + 1 / ((n : ℝ) + 1) < f ω} with hDn
  have hDmono : Monotone Dn := by
    intro n1 n2 hn ω hω
    simp only [hDn, Set.mem_setOf_eq] at hω ⊢
    have : 1 / ((n2 : ℝ) + 1) ≤ 1 / ((n1 : ℝ) + 1) := by
      apply one_div_le_one_div_of_le (by positivity)
      have : (n1 : ℝ) ≤ n2 := by exact_mod_cast hn
      linarith
    linarith
  have hDle : ∀ n, μ (Dn n) ≤ δ := by
    intro n
    have hlt : I < I + 1 / ((n : ℝ) + 1) := by
      have : 0 < 1 / ((n : ℝ) + 1) := by positivity
      linarith
    obtain ⟨y, ⟨i, hi, rfl⟩, hy⟩ := exists_lt_of_csInf_lt (hU.image G) hlt
    refine (measure_mono ?_).trans (h i hi)
    intro ω hω
    simp only [hDn, Set.mem_setOf_eq] at hω ⊢
    linarith
  have hsub : {ω | I < f ω} ⊆ ⋃ n, Dn n := by
    intro ω hω
    simp only [Set.mem_setOf_eq] at hω
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (show 0 < f ω - I by linarith)
    exact Set.mem_iUnion.2 ⟨n, by simp only [hDn, Set.mem_setOf_eq]; linarith⟩
  refine (measure_mono hsub).trans ?_
  rw [hDmono.measure_iUnion]
  exact iSup_le hDle
