-- Prove2me | solution 1 for Kyprianou.Ch05.WorkerF.extendedExponentFromTail
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T22:23:49.746681+00:00
-- url     : https://prove2.me/submissions/31a615b4-ca5f-4cb2-834f-eeb3e327c953

import Mathlib
open MeasureTheory Filter Set ProbabilityTheory
open scoped NNReal ENNReal Topology
set_option autoImplicit false


/-- Remove the positive exponential prefactor and take the limit. -/
theorem solution
    (a η c : ℝ) (J : ℝ → ℝ) (hη : 0 < η)
    (hJ : Tendsto J atTop (nhds 0))
    (hpos : ∀ᶠ u in atTop, 0 ≤ Real.exp (-a*u)/η*(c+J u)) : 0 ≤ c := by
  have hl : Tendsto (fun u => c+J u) atTop (nhds c) := by
    have hc : Tendsto (fun _ : ℝ => c) atTop (nhds c) := tendsto_const_nhds
    have h := hc.add hJ
    simpa only [add_zero] using h
  apply ge_of_tendsto hl
  filter_upwards [hpos] with u hu
  exact nonneg_of_mul_nonneg_right hu (div_pos (Real.exp_pos _) hη)
