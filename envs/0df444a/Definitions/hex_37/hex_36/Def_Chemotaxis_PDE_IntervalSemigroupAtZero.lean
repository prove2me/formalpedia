-- Prove2me | Definitions.hex_37.hex_36.Def_Chemotaxis_PDE_IntervalSemigroupAtZero
-- name    : Chemotaxis_PDE_IntervalSemigroupAtZero
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:56:50.178972+00:00
-- url     : https://prove2.me/theorems/37368a4d-0b17-5299-bf05-75cf3a586817
-- title:
--   Zero-time values of the Neumann image kernel and propagator
-- statement:
--   Let $K$ denote the full period-$2$ Neumann image kernel for $[0,1]$ and $S(t)$ the integral propagator associated with it. At time zero, for every real $x,y$ and every real-valued function $f$ on $\mathbb R$,
--   $$
--   K(0,x,y)=0,\qquad (S(0)f)(x)=0.
--   $$
--
--   These identities specify the value of the kernel and its integral operator at exactly zero time. They do not assert a limit as positive time tends to zero.
-- source:
--   Chemotaxis/PDE/IntervalSemigroupAtZero.lean, lines 63-77, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_7a.hex_e2.Def_Chemotaxis_PDE_Interval_IntervalNeumannFullKernel
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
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
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Order.LiminfLimsup

set_option maxSynthPendingDepth 3

section
open Chemotaxis.PDE
open MeasureTheory
open Chemotaxis.IntervalDomain
open Chemotaxis.IntervalNeumannFullKernel
namespace Chemotaxis.IntervalSemigroupAtZero
noncomputable section
/-- The period-`2` image Neumann kernel is **identically zero** at time `0`,
because each Gaussian image `heatKernel 0 _` vanishes (`heatKernel_zero`). -/
theorem intervalNeumannFullKernel_zero (x y : ℝ) :
    intervalNeumannFullKernel 0 x y = 0 := by
  unfold intervalNeumannFullKernel
  simp [heatKernel_zero]
/-- **The actual value of the propagator at time `0`.**
`intervalFullSemigroupOperator 0 f x = 0` for every `f`, `x` — the kernel is
identically zero, so the defining integral is the integral of the zero
integrand. -/
theorem intervalFullSemigroupOperator_zero (f : ℝ → ℝ) (x : ℝ) :
    intervalFullSemigroupOperator 0 f x = 0 := by
  unfold intervalFullSemigroupOperator
  simp [intervalNeumannFullKernel_zero]
end
end Chemotaxis.IntervalSemigroupAtZero
end


