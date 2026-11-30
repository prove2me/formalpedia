-- Prove2me | solution 1 for Kyprianou.Ch05.uniformSplitAverageBoundedContinuousV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T15:59:13.754052+00:00
-- url     : https://prove2.me/submissions/b0e76d44-cf51-42a3-a503-5186cc2b33dd

import Mathlib
import Definitions.hex_63.hex_3c.Def_Kyprianou_Ch05_WeakPassageObservables
open MeasureTheory ProbabilityTheory Filter Set Kyprianou.Ch05
open scoped NNReal ENNReal
set_option autoImplicit false
/-- Uniform averaging preserves bounded continuity by dominated convergence. -/
theorem solution
    (f : Real × Real → Real) (hf : IsBoundedContinuousTest f) :
    Continuous (fun v : Real => ∫ r in Icc (0 : Real) 1, f ((1-r)*v,r*v) ∂volume) ∧
      (∃ M : Real, 0 ≤ M ∧ ∀ v : Real,
        |∫ r in Icc (0 : Real) 1, f ((1-r)*v,r*v) ∂volume| ≤ M) := by
  have hfC : Continuous f := hf.1
  let m := (volume : Measure Real).restrict (Icc (0 : Real) 1)
  letI : IsFiniteMeasure m := isFiniteMeasure_restrict.mpr (by simp [Real.volume_Icc])
  obtain ⟨M,hM,hb⟩ := hf.2
  have hc (v : Real) : Continuous (fun r : Real => f ((1-r)*v,r*v)) := by fun_prop
  refine ⟨?_, M, hM, ?_⟩
  · apply continuous_iff_continuousAt.mpr
    intro v
    apply tendsto_integral_filter_of_dominated_convergence (bound := fun _ => M)
    · exact Eventually.of_forall fun z => (hc z).aestronglyMeasurable
    · exact Eventually.of_forall fun z => Eventually.of_forall fun r => by
        simpa only [Real.norm_eq_abs] using hb ((1-r)*z,r*z)
    · exact integrable_const M
    · exact Eventually.of_forall fun r =>
        (show Continuous (fun z : Real => f ((1-r)*z,r*z)) by fun_prop).continuousAt
  · intro v
    have h := norm_integral_le_of_norm_le_const (μ := m)
      (f := fun r : Real => f ((1-r)*v,r*v))
      (Eventually.of_forall fun r => by simpa only [Real.norm_eq_abs] using hb ((1-r)*v,r*v))
    simpa [m, Real.norm_eq_abs, measureReal_def, Measure.restrict_apply_univ, Real.volume_Icc] using h
