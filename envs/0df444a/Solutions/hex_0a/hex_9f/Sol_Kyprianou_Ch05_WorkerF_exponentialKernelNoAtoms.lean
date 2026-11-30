-- Prove2me | solution 1 for Kyprianou.Ch05.WorkerF.exponentialKernelNoAtoms
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T22:23:50.301931+00:00
-- url     : https://prove2.me/submissions/6c69220f-4d2f-4cbf-864e-21fa0aefa36e

import Mathlib
open MeasureTheory Filter Set ProbabilityTheory
open scoped NNReal ENNReal Topology
set_option autoImplicit false


/-- A measure with a Lebesgue density has no atoms. -/
theorem solution
    (g : ℝ → ℝ≥0∞) (u : ℝ) :
    ((volume : Measure ℝ).restrict (Ioi 0)).withDensity g {u} = 0 := by
  apply withDensity_absolutelyContinuous
  rw [Measure.restrict_apply (measurableSet_singleton u)]
  exact measure_mono_null inter_subset_left (measure_singleton u)
