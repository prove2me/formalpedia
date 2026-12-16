-- Prove2me | Definitions.hex_22.hex_93.Def_Chemotaxis_Paper2_IntervalDomainRestartedLpLinf
-- name    : Chemotaxis_Paper2_IntervalDomainRestartedLpLinf
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:41:38.800184+00:00
-- url     : https://prove2.me/theorems/229395be-49e0-5404-91fc-656f2fde76e5
-- title:
--   Explicit Constants for Short-Time $L^p$ to $L^\infty$ Smoothing of the Conjugate Neumann Operator
-- statement:
--   The bundle defines the following explicit constants. Let $$\vartheta=\sum_{n\in\mathbb Z}e^{-n^{2}},\qquad A=\frac{\vartheta}{\sqrt\pi},\qquad G=\frac1{\sqrt\pi}.$$ For a real exponent $p$ define the singularity exponent and the smoothing constant by $$\theta_p=\frac12+\frac1{2p},\qquad B_p=\bigl(\sqrt2\,A\bigr)^{1/p}\,\sqrt2\,G.$$ Here $A$ is the short-time constant of the full Neumann heat kernel and $G$ is the constant of the $L^\infty$ gradient bound with time factor $t^{-1/2}$. Both enter $B_p$, the constant of an expression of the form $B_p\,t^{-\theta_p}$.
--
--   The bundle contains only these definitions. It states no auxiliary lemma, no inequality and no property of the constants, in particular no summability or positivity statement.
--
--   The bundle fixes the numerical constants $A$, $G$, $B_p$ and the exponent $\theta_p$, which are the quantities appearing in a time-weighted bound $B_p\,t^{-\theta_p}$ for the conjugate Neumann operator acting from $L^p$. The estimates themselves are not part of this bundle.
-- source:
--   Chemotaxis/Paper2/IntervalDomainRestartedLpLinf.lean, lines 30-650, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_fe.hex_52.Def_Chemotaxis_PDE_Interval_HeatKernelGradientEstimates
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.MulExpNegMulSq
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Dist
import Mathlib.Logic.Equiv.Nat
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Order.Filter.Basic
import Mathlib.Tactic
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Topology.MetricSpace.Pseudo.Basic
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Topology.Sequences
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Topology.UniformSpace.UniformApproximation

set_option maxSynthPendingDepth 3

section
open MeasureTheory Set Filter
open scoped Topology Interval ENNReal
noncomputable section
namespace Chemotaxis.Paper2.IntervalDomainRestartedLpLinf
open Chemotaxis.IntervalDomain
open Chemotaxis.Paper2
open Chemotaxis.HeatKernelGradientEstimates
noncomputable def thetaOne : ℝ :=
  ∑' n : ℤ, Real.exp (-(n : ℝ) ^ 2)
noncomputable def fullHeatShortConstant : ℝ :=
  thetaOne / Real.sqrt Real.pi
noncomputable def conjugateLpLinftyTheta (p : ℝ) : ℝ :=
  1 / 2 + 1 / (2 * p)
noncomputable def conjugateLpLinftyConstant (p : ℝ) : ℝ :=
  (fullHeatShortConstant * 2 ^ (1 / 2 : ℝ)) ^ (1 / p) *
    (heatGradientLinftyLinftyConstant * 2 ^ (1 / 2 : ℝ))
end Chemotaxis.Paper2.IntervalDomainRestartedLpLinf
end
end


