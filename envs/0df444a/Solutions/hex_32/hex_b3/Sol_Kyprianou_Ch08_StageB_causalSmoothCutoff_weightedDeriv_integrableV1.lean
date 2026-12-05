-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.causalSmoothCutoff_weightedDeriv_integrableV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T12:36:22.489208+00:00
-- url     : https://prove2.me/submissions/127feb3a-19bf-4701-a31a-598d6a10c8cb

import Mathlib.Analysis.Calculus.FDeriv.Measurable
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

theorem solution
    (H β : ℝ → ℝ) (A C : ℝ) (hA : 0 < A)
    (hH : Integrable H volume) (hHz : ∀ t ≤ 0, H t = 0)
    (hHd : DifferentiableOn ℝ H (Ioi (0 : ℝ)))
    (hWI : IntegrableOn (fun t : ℝ => t * deriv H t) (Ioo (0 : ℝ) A) volume)
    (hβ : ContDiff ℝ 1 β)
    (hβz : ∀ t ≥ A, β t = 0)
    (hβB : ∀ t, ‖β t‖ ≤ C) (hβdB : ∀ t, ‖deriv β t‖ ≤ C) :
    Integrable (fun t : ℝ => t * deriv (β * H) t) volume := by
  have hβD := (contDiff_one_iff_deriv.mp hβ).1
  have hOn : IntegrableOn (fun t : ℝ => t * deriv (β * H) t) (Ioo (0 : ℝ) A) volume := by
    have hBound := (((hH.integrableOn (s := Ioo (0 : ℝ) A)).norm.const_mul (A*C)).add (hWI.norm.const_mul C))
    apply hBound.mono'
      (measurable_id.mul (measurable_deriv (β * H))).aestronglyMeasurable
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioo] with t ht
    have hd' := (hHd t ht.1).differentiableAt (Ioi_mem_nhds ht.1)
    change ‖t * deriv (β * H) t‖ ≤ A*C * ‖H t‖ + C * ‖t * deriv H t‖
    rw [show deriv (β*H) t = deriv β t * H t + β t * deriv H t from
      ((hβD t).hasDerivAt.mul hd'.hasDerivAt).deriv]
    rw [show t * (deriv β t * H t + β t * deriv H t) =
      (t * deriv β t) * H t + β t * (t * deriv H t) by ring]
    apply (norm_add_le _ _).trans
    simp only [norm_mul]
    have hT : ‖t‖ ≤ A := by rw [Real.norm_eq_abs, abs_of_pos ht.1]; exact ht.2.le
    have htB : ‖t‖ * ‖deriv β t‖ ≤ A*C :=
      mul_le_mul hT (hβdB t) (norm_nonneg _) hA.le
    exact add_le_add (mul_le_mul_of_nonneg_right htB (norm_nonneg _))
      (mul_le_mul_of_nonneg_right (hβB t) (mul_nonneg (norm_nonneg _) (norm_nonneg _)))
  have hInd := IntegrableOn.integrable_indicator hOn measurableSet_Ioo
  refine hInd.congr ?_
  have hAE : ∀ᵐ t ∂(volume : Measure ℝ), t ≠ A := by simp [ae_iff, measure_singleton]
  filter_upwards [hAE] with t ht
  by_cases ht' : t ∈ Ioo (0 : ℝ) A
  · exact indicator_of_mem ht' _
  · rw [indicator_of_notMem ht']
    rcases lt_or_gt_of_ne ht with hlt | hgt
    · have hn : t ≤ 0 := le_of_not_gt fun hp => ht' ⟨hp,hlt⟩
      rcases hn.eq_or_lt with hh | hh
      · rw [hh, zero_mul]
      · have hEq : β*H =ᶠ[𝓝 t] fun _ : ℝ => 0 := by
          filter_upwards [Iio_mem_nhds hh] with s hs
          simp [Pi.mul_apply, hHz s hs.le]
        rw [((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hEq).deriv, mul_zero]
    · have hEq : β*H =ᶠ[𝓝 t] fun _ : ℝ => 0 := by
        filter_upwards [Ioi_mem_nhds hgt] with s hs
        simp [Pi.mul_apply, hβz s hs.le]
      rw [((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hEq).deriv, mul_zero]


open MeasureTheory Filter Set
open scoped Topology


