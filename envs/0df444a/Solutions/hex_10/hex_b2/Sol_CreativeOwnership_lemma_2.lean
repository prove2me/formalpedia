-- Prove2me | solution 1 for CreativeOwnership.lemma_2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T04:09:38.587891+00:00
-- url     : https://prove2.me/submissions/3b0b1ed4-3732-4ca7-91b4-f1794c6c35a1

import Mathlib

open MeasureTheory Filter

theorem solution {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Z : ℕ → Ω → ℝ) (hmeas : ∀ i, Measurable (Z i)) (hpos : ∀ i ω, 0 < Z i ω)
    (h1 : ∀ ε : ℝ, 0 < ε → ∀ᵐ ω ∂P, ∃ N : ℕ, ∀ n ≥ N, ∃ i < n, Z n ω ≤ (1 + ε) * Z i ω)
    (h2 : ∀ᵐ ω ∂P, Tendsto (fun n : ℕ =>
      (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one (fun i => Z i ω)) atTop atTop) :
    ∀ ε : ℝ, 0 < ε → ∀ᵐ ω ∂P, ∃ N : ℕ, ∀ n ≥ N, ∀ j < n, ∀ i < n,
      ∃ k < n, k ≠ j ∧ Z i ω ≤ (1 + ε) * Z k ω := by
  intro ε hε
  filter_upwards [h1 ε hε, h2] with ω ⟨N0, hN0⟩ hdiv
  -- bound on the first N0 values
  set B : ℝ := ∑ i ∈ Finset.range N0, Z i ω with hB
  have hBi : ∀ i < N0, Z i ω ≤ B := by
    intro i hi
    exact Finset.single_le_sum (f := fun i => Z i ω) (fun k _ => (hpos k ω).le)
      (Finset.mem_range.mpr hi)
  obtain ⟨N1, hN1⟩ := (hdiv.eventually (eventually_gt_atTop B)).exists
  refine ⟨N1 + 1, fun n hn j hj i hi => ?_⟩
  have hne : (Finset.range n).Nonempty := ⟨0, Finset.mem_range.mpr (by omega)⟩
  obtain ⟨a, ha, hamax⟩ := Finset.exists_max_image (Finset.range n) (fun i => Z i ω) hne
  rw [Finset.mem_range] at ha
  -- the argmax exceeds B
  have haB : B < Z a ω := by
    refine lt_of_lt_of_le hN1 ?_
    apply Finset.sup'_le
    intro b hb
    exact hamax b (Finset.mem_range.mpr (by rw [Finset.mem_range] at hb; omega))
  have haN0 : N0 ≤ a := by
    by_contra h
    push Not at h
    exact absurd (hBi a h) (not_le.mpr haB)
  have hZi : Z i ω ≤ Z a ω := hamax i (Finset.mem_range.mpr hi)
  by_cases haj : a = j
  · obtain ⟨k, hk, hkle⟩ := hN0 a haN0
    refine ⟨k, by omega, by omega, le_trans hZi hkle⟩
  · refine ⟨a, ha, haj, le_trans hZi ?_⟩
    nlinarith [hpos a ω]
