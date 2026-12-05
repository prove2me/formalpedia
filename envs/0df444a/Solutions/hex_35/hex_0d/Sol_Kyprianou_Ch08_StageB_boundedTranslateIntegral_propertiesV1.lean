-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.boundedTranslateIntegral_propertiesV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T12:33:15.807708+00:00
-- url     : https://prove2.me/submissions/0fc461e7-854c-4c4b-9909-59c88bda6a65

import Definitions.hex_f7.hex_37.Def_Kyprianou_Ch08_CausalSmoothnessOperators_v1
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Convolution
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.EMetricSpace.BoundedVariation
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

open MeasureTheory Set Filter Function Metric Kyprianou.Ch08.StageB
open scoped NNReal ENNReal Topology ContDiff Convolution
set_option autoImplicit false

theorem solution (H f : ℝ → ℝ) (C : ℝ)
    (hH : Integrable H volume) (hHm : Measurable H)
    (hf : Continuous f) (hC : ∀ x, ‖f x‖ ≤ C) :
    (∀ x, Integrable (fun t : ℝ => H t * f (x-t)) volume) ∧
    (∀ x, ‖boundedTranslateIntegralV1 H f x‖ ≤ (∫ t : ℝ, ‖H t‖) * C) ∧
    Continuous (boundedTranslateIntegralV1 H f) := by
  have hm (x : ℝ) : Measurable (fun t : ℝ => H t * f (x-t)) :=
    hHm.mul (hf.measurable.comp (measurable_const.sub measurable_id))
  have hb (x t : ℝ) : ‖H t * f (x-t)‖ ≤ ‖H t‖ * C := by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hC (x-t)) (norm_nonneg _)
  have hI (x : ℝ) : Integrable (fun t : ℝ => H t * f (x-t)) volume :=
    (hH.norm.mul_const C).mono' (hm x).aestronglyMeasurable (Eventually.of_forall (hb x))
  refine ⟨hI, ?_, ?_⟩
  · intro x
    unfold boundedTranslateIntegralV1
    calc
      _ ≤ ∫ t : ℝ, ‖H t‖ * C := norm_integral_le_of_norm_le (hH.norm.mul_const C)
        (Eventually.of_forall (hb x))
      _ = _ := integral_mul_const _ _
  · refine continuous_iff_continuousAt.mpr fun x => ?_
    change Tendsto (fun z : ℝ => ∫ t : ℝ, H t * f (z-t)) (𝓝 x)
      (𝓝 (∫ t : ℝ, H t * f (x-t)))
    refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_ (hH.norm.mul_const C) ?_
    · exact Eventually.of_forall fun z => (hm z).aestronglyMeasurable
    · exact Eventually.of_forall fun z => Eventually.of_forall (hb z)
    · exact Eventually.of_forall fun t =>
        ((continuous_const.mul (hf.comp (continuous_id.sub continuous_const))).continuousAt).tendsto


