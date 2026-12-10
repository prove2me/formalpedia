-- Prove2me | solution 1 for Mata2024.Bridges.finiteStateIntegralPartition
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T17:14:24.396087+00:00
-- url     : https://prove2.me/submissions/980262e9-b19b-47e0-83c7-aa08274fa333

import Mathlib
open MeasureTheory Set Filter
open scoped ENNReal
noncomputable section
set_option autoImplicit false

theorem solution {Ω E : Type} [MeasurableSpace Ω] [Fintype E] [DecidableEq E]
    (P : Measure Ω) (Z : Ω → E) (hZ : ∀ i, MeasurableSet {ω | Z ω = i})
    (f : Ω → ℝ≥0∞) :
    (∫⁻ ω, f ω ∂P) = ∑ j : E, ∫⁻ ω in {ω | Z ω = j}, f ω ∂P := by
  have h : (Set.univ : Set Ω) = ⋃ j ∈ (Finset.univ : Finset E), {ω | Z ω = j} := by
    ext ω; simp
  conv_lhs => rw [← Measure.restrict_univ (μ := P), h]
  rw [lintegral_biUnion_finset]
  · intro i _ j _ hij
    exact Set.disjoint_left.mpr fun ω h1 h2 => hij (by simp only [mem_setOf_eq] at h1 h2; rw [← h1, ← h2])
  · intro j _; exact hZ j
