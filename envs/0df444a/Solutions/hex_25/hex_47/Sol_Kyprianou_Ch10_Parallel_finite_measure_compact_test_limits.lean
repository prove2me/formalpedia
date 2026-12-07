-- Prove2me | solution 1 for Kyprianou.Ch10.Parallel.finite_measure_compact_test_limits
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T17:31:10.699613+00:00
-- url     : https://prove2.me/submissions/a4017080-055a-4bd6-a38a-5731e2d49da0

import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Topology.Sequences

open Filter MeasureTheory
open scoped Topology NNReal
set_option autoImplicit false


theorem solution
    {E : Type*} [TopologicalSpace E] [MeasurableSpace E] [T2Space E]
    [CompactSpace E] [BorelSpace E] (ρ : ℕ → FiniteMeasure E) (C : ℝ≥0)
    (hb : ∀ᶠ n in atTop, (ρ n).mass ≤ C) :
    ∃ M : FiniteMeasure E, ∀ (f : C(E, ℝ)) (a : ℝ),
      Tendsto (fun n => ∫ x, f x ∂(ρ n : Measure E)) atTop (𝓝 a) →
        (∫ x, f x ∂(M : Measure E)) = a := by
  have hc := isCompact_setOfPred_finiteMeasure_le_of_compactSpace E C
  obtain ⟨M, _, hM⟩ := hc.exists_mapClusterPt (u := ρ)
    (tendsto_principal.mpr hb)
  refine ⟨M, fun f a ha => ?_⟩
  have hf := FiniteMeasure.continuous_integral_continuousMap f
  have htest := hM.continuousAt_comp hf.continuousAt
  obtain ⟨φ, hφ, htestφ⟩ := htest.tendsto_subseq
  exact tendsto_nhds_unique htestφ (ha.comp hφ.tendsto_atTop)
