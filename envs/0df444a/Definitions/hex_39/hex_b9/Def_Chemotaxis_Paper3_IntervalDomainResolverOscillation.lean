-- Prove2me | Definitions.hex_39.hex_b9.Def_Chemotaxis_Paper3_IntervalDomainResolverOscillation
-- name    : Chemotaxis_Paper3_IntervalDomainResolverOscillation
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:50:16.322419+00:00
-- url     : https://prove2.me/theorems/39b9eff0-22a7-53e3-975b-d6f264113475
-- title:
--   Resolvent Gradient Constants for Source Oscillation
-- statement:
--   For the Neumann interval gradient weights $g_k=k\pi/(\mu+(k\pi)^2)$, define the physical and normalized constants by
--   $$
--   C=2\left(\sum_{k\ge0}g_k^2\right)^{1/2},\qquad M_0=\sqrt{\mu}\,C.
--   $$
--   The physical constant multiplies $\nu(u_{\max}^\gamma-u_{\min}^\gamma)$ in the bound for the absolute signal gradient. With $V=v/v_*$ and population levels normalized by $u_*$, the corresponding factor is $M_0\sqrt{\mu}$ multiplying $U_{\max}^\gamma-U_{\min}^\gamma$.
--
--   The two definitions express the same resolvent gradient estimate in physical and normalized variables for use in the rectangle comparison.
-- source:
--   Chemotaxis/Paper3/IntervalDomainResolverOscillation.lean, lines 25-41, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_1c.hex_18.Def_Chemotaxis_PDE_Interval_IntervalNeumannEllipticResolverR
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
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Convex.Integral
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
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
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
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Gamma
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
import Mathlib.Topology.MetricSpace.Pseudo.Basic
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Topology.Sequences
import Mathlib.Topology.TietzeExtension
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Topology.UniformSpace.UniformApproximation

set_option maxSynthPendingDepth 3

section
open MeasureTheory intervalIntegral
open Chemotaxis.IntervalDomain Chemotaxis.PDE
open Chemotaxis.PDE.ResolventEstimate
open Chemotaxis.Paper2
open scoped BigOperators
namespace Chemotaxis.Paper3
noncomputable section
/-- The concrete coefficient-space constant in the interval resolver estimate
`|d/dx R(u)| <= C * nu * (uMax^gamma-uMin^gamma)`. -/
def unitIntervalResolverGradientOscillationConstant (p : CM2Params) : ℝ :=
  2 * Real.sqrt
    (∑' k : ℕ, (intervalNeumannResolverGradWeight p k) ^ 2)
/-- The normalized constant used in the Paper 3 rectangle system.  With
`V = v/vStar`, the physical estimate becomes
`|V_x| <= M0 * sqrt(mu) * (Umax^gamma-Umin^gamma)`. -/
def unitIntervalNormalizedResolverGradientConstant (p : CM2Params) : ℝ :=
  Real.sqrt p.μ * unitIntervalResolverGradientOscillationConstant p
end
end Chemotaxis.Paper3
end


