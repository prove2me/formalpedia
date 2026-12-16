-- Prove2me | Definitions.hex_90.hex_96.Def_Chemotaxis_Paper3_IntervalDomainDuhamelConvolution
-- name    : Chemotaxis_Paper3_IntervalDomainDuhamelConvolution
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T20:53:31.616706+00:00
-- url     : https://prove2.me/theorems/90960e2a-cbc1-5f2d-a4f5-d07cb235d568
-- title:
--   Singular Duhamel kernel and its Gamma normalization
-- statement:
--   For exponent $\theta$ and decay parameter $d$, define the kernel $K_{\theta,d}$ and its associated Gamma expression $M_{\theta,d}$ by
--   $$
--   K_{\theta,d}(r)=r^{-\theta}e^{-dr},\qquad M_{\theta,d}=d^{\theta-1}\Gamma(1-\theta).
--   $$
--
--   These definitions supply the singular time-convolution kernel and its mass factor in estimates that retain part of the exponential decay.
-- source:
--   Chemotaxis/Paper3/IntervalDomainDuhamelConvolution.lean, lines 18-24, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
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
namespace Chemotaxis.Paper3
open MeasureTheory Set Real
noncomputable section
/-- Positive singular kernel after reserving half of the exponential decay. -/
def reservedSingularKernel (theta d r : ℝ) : ℝ :=
  r ^ (-theta) * Real.exp (-d * r)
/-- The integrable Gamma constant for `reservedSingularKernel`. -/
def reservedSingularKernelMass (theta d : ℝ) : ℝ :=
  d ^ (theta - 1) * Real.Gamma (1 - theta)
end
end Chemotaxis.Paper3
end


