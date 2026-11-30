-- Prove2me | solution 1 for Kyprianou.Ch05.infiniteSigmaFiniteLargeRestrictionV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T19:57:52.61103+00:00
-- url     : https://prove2.me/submissions/23465e10-a0b7-4570-bf68-ce732594151b

import Mathlib
import Definitions.hex_80.hex_55.Def_LeanLevy_Levy_LevyKhintchine
import Definitions.hex_87.hex_70.Def_Kyprianou_Ch01_LevyTripletExponent
open MeasureTheory ProbabilityTheory Filter Set Function Topology
open scoped NNReal ENNReal BigOperators
set_option autoImplicit false

/-- Infinite sigma-finite measure admits arbitrarily large finite restrictions. -/
theorem solution
    (ν : Measure ℝ) [SigmaFinite ν]
    (hν : ν univ = ⊤) (M : ℝ≥0∞) (hM : M < ⊤) :
    ∃ s : Set ℝ, MeasurableSet s ∧ M < ν s ∧ ν s < ⊤ := by
  have h := tendsto_measure_iUnion_atTop (μ := ν) (monotone_spanningSets ν)
  rw [iUnion_spanningSets, hν] at h
  obtain ⟨n, hn⟩ := (h.eventually (Ioi_mem_nhds hM)).exists
  exact ⟨spanningSets ν n, measurableSet_spanningSets ν n,
    hn, measure_spanningSets_lt_top ν n⟩

