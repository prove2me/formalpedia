-- Prove2me | solution 1 for FoundationsML.ModelSelection.prob_ge_one_sub_of_compl_le
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T23:53:58.210243+00:00
-- url     : https://prove2.me/submissions/c9640189-5007-4794-9271-d8b16466e75f

import Mathlib

open MeasureTheory

theorem solution {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (E : Set Ω) (δ : ℝ) (hδ : 0 ≤ δ) (h : μ Eᶜ ≤ ENNReal.ofReal δ) :
    1 - δ ≤ (μ E).toReal := by
  have huniv : (1 : ENNReal) ≤ μ E + ENNReal.ofReal δ := by
    calc (1 : ENNReal) = μ Set.univ := measure_univ.symm
      _ = μ (E ∪ Eᶜ) := by rw [Set.union_compl_self]
      _ ≤ μ E + μ Eᶜ := measure_union_le _ _
      _ ≤ μ E + ENNReal.ofReal δ := add_le_add le_rfl h
  have hfin : μ E ≠ ⊤ := measure_ne_top _ _
  have := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hfin, ENNReal.ofReal_ne_top⟩) huniv
  rw [ENNReal.toReal_add hfin ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hδ,
    ENNReal.toReal_one] at this
  linarith
