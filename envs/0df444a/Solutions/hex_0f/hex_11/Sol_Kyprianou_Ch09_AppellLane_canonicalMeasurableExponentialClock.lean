-- Prove2me | solution 1 for Kyprianou.Ch09.AppellLane.canonicalMeasurableExponentialClock
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T18:33:02.039361+00:00
-- url     : https://prove2.me/submissions/0438a7f2-dd44-4e18-aa39-b8689c694554

import Mathlib.Probability.Distributions.Exponential
import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Tactic.Linarith
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

theorem solution (q : ℝ) (hq : 0 < q) :
    IsProbabilityMeasure (ProbabilityTheory.expMeasure q) ∧
    Measurable (fun r : ℝ => (r.toNNReal : WithTop ℝ≥0)) ∧
    ∀ t : ℝ≥0, ProbabilityTheory.expMeasure q
      {r : ℝ | (t : WithTop ℝ≥0) < (r.toNNReal : WithTop ℝ≥0)} =
      ENNReal.ofReal (Real.exp (-q * (t : ℝ))) := by
  let μ := ProbabilityTheory.expMeasure q
  letI : IsProbabilityMeasure μ := ProbabilityTheory.isProbabilityMeasure_expMeasure hq
  refine ⟨‹IsProbabilityMeasure μ›,
    WithTop.measurable_coe.comp continuous_real_toNNReal.measurable, ?_⟩
  intro t
  have hset : {r : ℝ | (t : WithTop ℝ≥0) < (r.toNNReal : WithTop ℝ≥0)} =
      Ioi (t : ℝ) := by
    ext r
    exact WithTop.coe_lt_coe.trans Real.lt_toNNReal_iff_coe_lt
  change μ _ = _
  rw [hset]
  have hcdf := ProbabilityTheory.cdf_expMeasure_eq hq (t : ℝ)
  rw [if_pos (show (0 : ℝ) ≤ (t : ℝ) from NNReal.zero_le_coe), ProbabilityTheory.cdf_eq_real] at hcdf
  change μ.real (Iic (t : ℝ)) = _ at hcdf
  have hs := probReal_add_probReal_compl (μ := μ) (measurableSet_Iic (a := (t : ℝ)))
  rw [compl_Iic, hcdf] at hs
  have ht : μ.real (Ioi (t : ℝ)) = Real.exp (-q * (t : ℝ)) := by
    rw [neg_mul] 
    linarith
  rw [← ht, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top μ _)]
