-- Prove2me | Definitions.hex_a8.hex_53.Def_Chemotaxis_PDE_Interval_IntervalDomainContinuousExtension
-- name    : Chemotaxis_PDE_Interval_IntervalDomainContinuousExtension
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:56:53.731582+00:00
-- url     : https://prove2.me/theorems/a853ba43-f132-5f16-a447-8af276b96a99
-- title:
--   Constant Extension and Invariance of Interval Operators
-- statement:
--   For a real function $f$ on $[0,1]$ with its inherited topology, the constant extension to $\mathbb R$ is defined by retaining the endpoint values outside the interval.
--
--   $$
--   Ef(x)=\begin{cases}
--   f(0)&x\le0\\
--   f(x)&0<x<1\\
--   f(1)&x\ge1
--   \end{cases}
--   $$
--
--   The extension agrees with the zero extension on $[0,1]$ and is continuous on $\mathbb R$ whenever $f$ is continuous on $[0,1]$. For every $f$ and every $n\in\mathbb N$, the two extensions have the same interval cosine coefficient of index $n$. The full interval Neumann heat operator also takes the same value on the two extensions for every real $t$ and $x$.
--
--   The definition gives a globally continuous representative for continuous interval data. The auxiliary identities ensure that changing the extension leaves the interval cosine coefficients and the full interval heat operator unchanged.
-- source:
--   Chemotaxis/PDE/Interval/IntervalDomainContinuousExtension.lean, lines 23-97, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_7a.hex_e2.Def_Chemotaxis_PDE_Interval_IntervalNeumannFullKernel
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.MulExpNegMulSq
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic
import Mathlib.Topology.Order.LiminfLimsup

set_option maxSynthPendingDepth 3

section
open Set Filter Topology MeasureTheory
noncomputable section
namespace Chemotaxis.IntervalDomain
instance : TopologicalSpace intervalDomainPoint := instTopologicalSpaceSubtype
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
/-- Constant extension of a subtype function to ℝ: f(0) for x ≤ 0,
f(1) for x ≥ 1, f(x) for x ∈ [0,1]. Globally continuous when f is
continuous on the subtype. -/
def intervalDomainConstExtend (f : intervalDomainPoint → ℝ) : ℝ → ℝ :=
  fun x =>
    if h0 : x ≤ 0 then f ⟨0, ⟨le_refl _, zero_le_one⟩⟩
    else if h1 : 1 ≤ x then f ⟨1, ⟨zero_le_one, le_refl _⟩⟩
    else f ⟨x, ⟨(not_le.mp h0).le, (not_le.mp h1).le⟩⟩
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
/-- The constant extension agrees with the lift on [0,1]. -/
theorem constExtend_eq_lift_on_Icc {f : intervalDomainPoint → ℝ}
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    intervalDomainConstExtend f x = intervalDomainLift f x := by
  simp only [intervalDomainConstExtend, intervalDomainLift, dif_pos hx]
  by_cases hle : x ≤ 0
  · have hx0 : x = 0 := le_antisymm hle hx.1
    subst hx0; simp ; rfl
  · simp only [dif_neg hle]
    by_cases hle1 : 1 ≤ x
    · have hx1 : x = 1 := le_antisymm hx.2 hle1
      subst hx1; simp ; rfl
    · simp only [dif_neg hle1]
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
/-- The constant extension is globally continuous when f is continuous
on the subtype. This is the paper-faithful replacement for the false
`Continuous (intervalDomainLift f)`. -/
theorem constExtend_continuous {f : intervalDomainPoint → ℝ}
    (hf : Continuous f) : Continuous (intervalDomainConstExtend f) := by
  suffices h : intervalDomainConstExtend f = Set.IccExtend (zero_le_one (α := ℝ)) f by
    rw [h]; exact hf.Icc_extend'
  funext x
  simp only [intervalDomainConstExtend, Set.IccExtend, Set.projIcc, Function.comp]
  split_ifs with h0 h1
  · congr 1; exact Subtype.ext (by
      simp [min_eq_right (h0.trans zero_le_one), max_eq_left h0])
  · congr 1; exact Subtype.ext (by
      simp [min_eq_left h1])
  · have h0' : 0 ≤ x := (not_le.mp h0).le
    have h1' : x ≤ 1 := (not_le.mp h1).le
    congr 1; exact Subtype.ext (by simp [min_eq_right h1', max_eq_right h0'])
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
/-- The cosine coefficients of the constant extension equal those of the lift.
Both integrate f against cos(nπy) over [0,1], where they agree. -/
theorem cosineCoeffs_constExtend_eq_lift (f : intervalDomainPoint → ℝ) (n : ℕ) :
    Chemotaxis.IntervalNeumannFullKernel.cosineCoeffs (intervalDomainConstExtend f) n =
    Chemotaxis.IntervalNeumannFullKernel.cosineCoeffs (intervalDomainLift f) n := by
  suffices hraw : ∀ m : ℕ, Chemotaxis.HeatKernelGradientEstimates.unitIntervalCosineRawCoeff
      (fun x => (intervalDomainConstExtend f x : ℂ)) m =
    Chemotaxis.HeatKernelGradientEstimates.unitIntervalCosineRawCoeff
      (fun x => (intervalDomainLift f x : ℂ)) m by
    simp only [Chemotaxis.IntervalNeumannFullKernel.cosineCoeffs,
      Chemotaxis.HeatKernelGradientEstimates.unitIntervalNeumannCosineCoeff, hraw]
  intro m
  simp only [Chemotaxis.HeatKernelGradientEstimates.unitIntervalCosineRawCoeff]
  apply intervalIntegral.integral_congr
  intro x hx
  rw [Set.uIcc_of_le (by norm_num : (0:ℝ) ≤ 1)] at hx
  simp only [constExtend_eq_lift_on_Icc hx]
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
/-- The semigroup operator of the constant extension equals that of the lift.
S(t) integrates against the kernel over [0,1], where both agree. -/
theorem semigroupOperator_constExtend_eq_lift
    {f : intervalDomainPoint → ℝ} {t x : ℝ} :
    Chemotaxis.IntervalNeumannFullKernel.intervalFullSemigroupOperator t
      (intervalDomainConstExtend f) x =
    Chemotaxis.IntervalNeumannFullKernel.intervalFullSemigroupOperator t
      (intervalDomainLift f) x := by
  simp only [Chemotaxis.IntervalNeumannFullKernel.intervalFullSemigroupOperator,
    intervalMeasure, intervalSet]
  apply MeasureTheory.integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
  rw [constExtend_eq_lift_on_Icc hy]
end Chemotaxis.IntervalDomain
end
end


