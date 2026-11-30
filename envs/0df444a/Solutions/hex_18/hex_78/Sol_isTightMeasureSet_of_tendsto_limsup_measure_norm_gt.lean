-- Prove2me | solution 1 for isTightMeasureSet_of_tendsto_limsup_measure_norm_gt
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:25:12.504081+00:00
-- url     : https://prove2.me/submissions/6ce6fd10-6a68-426a-a525-86cc7326620d

import Mathlib.MeasureTheory.Measure.IntegralCharFun
import Mathlib.MeasureTheory.Measure.TightNormed
import Mathlib.Analysis.Fourier.BoundedContinuousFunctionChar
import Mathlib.Analysis.Fourier.FourierTransform
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.MeasureTheory.Group.IntegralConvolution
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.FiniteMeasureExt
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.Topology.MetricSpace.Sequences
import Mathlib.Order.Monotone.Union
import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Definitions.hex_f6.hex_66.Def_SLT_GaussianPoincare_LevyContinuity
import Theorems.hex_31.hex_b0.Thm_contDiff_charFun
import Theorems.hex_de.hex_ea.Thm_continuous_charFun
attribute [local fun_prop] contDiff_charFun
attribute [local fun_prop] continuous_charFun

set_option autoImplicit false
noncomputable section
open Filter MeasureTheory ProbabilityTheory BoundedContinuousFunction Real RCLike
open scoped Topology RealInnerProductSpace ENNReal NNReal Nat
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology RealInnerProductSpace
variable {E : Type*} {mE : MeasurableSpace E} [NormedAddCommGroup E]
variable [BorelSpace E] {μ : ℕ → Measure E} [∀ i, IsFiniteMeasure (μ i)]
variable [NormedSpace ℝ E] [FiniteDimensional ℝ E]
theorem _root_.solution
    (h : Tendsto (fun r : ℝ ↦ limsup (fun n ↦ μ n {x | r < ‖x‖}) atTop) atTop (𝓝 0)) :
    IsTightMeasureSet (Set.range μ) := by
  refine isTightMeasureSet_of_tendsto_measure_norm_gt ?_
  simp_rw [iSup_range]
  refine Nat.tendsto_iSup_of_tendsto_limsup (fun n ↦ ?_) h fun n u v huv ↦ ?_
  · have h_tight : IsTightMeasureSet {μ n} := isTightMeasureSet_singleton
    rw [isTightMeasureSet_iff_tendsto_measure_norm_gt] at h_tight
    simpa using h_tight
  · refine measure_mono fun x hx ↦ ?_
    simp only [Set.mem_setOf_eq] at hx ⊢
    exact huv.trans_lt hx
