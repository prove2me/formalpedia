-- Prove2me | solution 1 for FoundationsML.MultiClass.penalized_oracle_inequality_combination_step
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T12:39:22.399124+00:00
-- url     : https://prove2.me/submissions/139503b3-d7ff-41c1-b82c-293d36aae78a

import Mathlib

open MeasureTheory

theorem solution {Ω I : Type} [MeasurableSpace Ω] (μ : Measure Ω) [Nonempty I]
    (R : Ω → ℝ) (Pn : Ω → I → ℝ) (P Ψ : I → ℝ) (hPn : ∀ ω i, 0 ≤ Pn ω i) (hP : ∀ i, 0 ≤ P i)
    (hΨ : ∀ i, 0 ≤ Ψ i) (t c : ℝ) :
    (∀ ω, (⨅ i, (Pn ω i + Ψ i)) + t + c > (⨅ i, (P i + 2 * Ψ i)) + 2 * t + 2 * c →
      ∃ i, Pn ω i > P i + Ψ i + t + c) ∧
    μ {ω | R ω > (⨅ i, (P i + 2 * Ψ i)) + 2 * t + 2 * c} ≤
      μ {ω | R ω > (⨅ i, (Pn ω i + Ψ i)) + t + c} +
        μ {ω | ∃ i, Pn ω i > P i + Ψ i + t + c} := by
  have hb2 : BddBelow (Set.range fun i => P i + 2 * Ψ i) :=
    ⟨0, by rintro _ ⟨i, rfl⟩; have := hP i; have := hΨ i; linarith⟩
  have hb1 : ∀ ω, BddBelow (Set.range fun i => Pn ω i + Ψ i) := fun ω =>
    ⟨0, by rintro _ ⟨i, rfl⟩; have := hPn ω i; have := hΨ i; linarith⟩
  have key : ∀ ω, (⨅ i, (Pn ω i + Ψ i)) + t + c > (⨅ i, (P i + 2 * Ψ i)) + 2 * t + 2 * c →
      ∃ i, Pn ω i > P i + Ψ i + t + c := by
    intro ω h
    have hlt : (⨅ i, (P i + 2 * Ψ i)) < (⨅ i, (Pn ω i + Ψ i)) - t - c := by linarith
    obtain ⟨i, hi⟩ := exists_lt_of_ciInf_lt hlt
    refine ⟨i, ?_⟩
    have := ciInf_le (hb1 ω) i
    linarith
  refine ⟨key, ?_⟩
  calc μ {ω | R ω > (⨅ i, (P i + 2 * Ψ i)) + 2 * t + 2 * c}
      ≤ μ ({ω | R ω > (⨅ i, (Pn ω i + Ψ i)) + t + c} ∪
          {ω | ∃ i, Pn ω i > P i + Ψ i + t + c}) := by
        apply measure_mono
        intro ω hω
        simp only [Set.mem_setOf_eq] at hω
        by_cases h : R ω > (⨅ i, (Pn ω i + Ψ i)) + t + c
        · exact Or.inl h
        · right
          exact key ω (by push Not at h; linarith)
    _ ≤ _ := measure_union_le _ _
