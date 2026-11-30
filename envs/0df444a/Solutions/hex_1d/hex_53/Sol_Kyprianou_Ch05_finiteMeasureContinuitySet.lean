-- Prove2me | solution 1 for Kyprianou.Ch05.finiteMeasureContinuitySet
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T16:14:08.651867+00:00
-- url     : https://prove2.me/submissions/ee027e65-fe72-4601-9429-3ca92e97ae8c

import Mathlib
import Definitions.hex_41.hex_9e.Def_Kyprianou_Ch05_RegularVariation
open MeasureTheory Filter Set
open scoped NNReal ENNReal
set_option autoImplicit false
/-- Continuity sets for finite measures, by normalisation and total mass convergence. -/
theorem solution
    {I : Type} (l : Filter I) (N : I → FiniteMeasure Real) (R : FiniteMeasure Real)
    (h : Tendsto N l (nhds R)) (S : Set Real)
    (hnull : (R : Measure Real) (frontier S) = 0) :
    Tendsto (fun i => ((N i : Measure Real) S).toReal) l
      (nhds (((R : Measure Real) S).toReal)) := by
  change Tendsto (fun i => (N i S : Real)) l (nhds (R S : Real))
  have hm := h.mass
  by_cases hr : R = 0
  · have h0 : Tendsto (fun i => N i S) l (nhds 0) := by
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (by simpa [hr] using hm)
      · intro i; exact bot_le
      · intro i; exact (N i).apply_le_mass S
    have hc : Tendsto (fun i => (N i S : Real)) l (nhds (0 : Real)) :=
      NNReal.continuous_coe.continuousAt.tendsto.comp h0
    rw [hr]
    exact hc
  · have hnorm := FiniteMeasure.tendsto_normalize_of_tendsto h hr
    have hz : (R.normalize : Measure Real) (frontier S) = 0 := by
      rw [R.toMeasure_normalize_eq_of_nonzero hr, Measure.coe_nnreal_smul_apply, hnull, mul_zero]
    have hc := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto hnorm
      (E := S) (by simpa using hz)
    have hp := hm.mul hc
    simp only [← FiniteMeasure.self_eq_mass_mul_normalize] at hp
    exact NNReal.continuous_coe.continuousAt.tendsto.comp hp
