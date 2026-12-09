-- Prove2me | solution 1 for Noba2021.Bridges.finiteStoppingEventMeasurable
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T15:00:32.395267+00:00
-- url     : https://prove2.me/submissions/ad7c7ee8-d4c5-4273-8c68-b11f19079e9f

import Mathlib
open MeasureTheory Set Filter
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] (F : Filtration ℝ≥0 mΩ)
    (τ : Ω → WithTop ℝ≥0) (hτ : IsStoppingTime F τ) :
    MeasurableSet {ω | τ ω ≠ ⊤} := by
  have he : {ω | τ ω ≠ ⊤} = ⋃ n : ℕ, {ω | τ ω ≤ (n:ℝ≥0)} := by
    ext ω
    simp only [mem_setOf_eq,mem_iUnion]
    cases h : τ ω with
    | top => simp
    | coe r =>
      obtain ⟨n,hn⟩ := exists_nat_ge r
      exact iff_of_true WithTop.coe_ne_top ⟨n,WithTop.coe_le_coe.mpr hn⟩
  rw [he]
  exact MeasurableSet.iUnion (fun n => (F.le (n:ℝ≥0)) _ (hτ (n:ℝ≥0)))
