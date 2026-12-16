-- Prove2me | Definitions.hex_cd.hex_99.Def_Chemotaxis_Paper2_IntervalDomainLpTimeLeibniz
-- name    : Chemotaxis_Paper2_IntervalDomainLpTimeLeibniz
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:14:11.550209+00:00
-- url     : https://prove2.me/theorems/cd99584c-e069-5c7b-a4d3-1ce0d95da578
-- title:
--   Power energy of the density on the unit interval and its time derivative integrand
-- statement:
--   Let $u$ be a time dependent family of profiles $u(t,\cdot)$ on $[0,1]$, and for a profile $f$ on $[0,1]$ write $\tilde f$ for its extension by zero to $\mathbb R$. For a real exponent $q$ two objects are defined, the powers being real powers of the values of $\tilde u$.
--
--   The power energy of $u$ is
--   $$
--   E_q(t)=\int_0^1\bigl(\tilde u(t,y)\bigr)^{q}\,dy,\qquad t\in\mathbb R,
--   $$
--   and the pointwise time derivative integrand is
--   $$
--   H_q(t,y)=q\,\bigl(\tilde u(t,y)\bigr)^{q-1}\,\partial_t\tilde u(t,y),\qquad t,y\in\mathbb R,
--   $$
--   where $\partial_t\tilde u(t,y)$ denotes the derivative at time $t$ of the map $s\mapsto\tilde u(s,y)$. Thus $H_q$ has the form of the chain rule derivative of $\tilde u^{\,q}$ in time.
--
--   No auxiliary facts are stated in this bundle, and no property of $u$ is assumed, so these are definitions only.
--
--   The bundle fixes the two quantities, the $q$th power integral of the density over $[0,1]$ and the chain rule time derivative of the integrand.
-- source:
--   Chemotaxis/Paper2/IntervalDomainLpTimeLeibniz.lean, lines 16-23, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_2e.hex_dd.Def_Chemotaxis_PDE_Interval_IntervalDomain
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.MulExpNegMulSq
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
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
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Topology.Sequences

set_option maxSynthPendingDepth 3

section
open Chemotaxis.Paper2
open Chemotaxis.IntervalDomain MeasureTheory
open scoped Topology
namespace Chemotaxis.Paper2
noncomputable section
def intervalDomainPowerEnergy
    (q : ℝ) (u : ℝ → intervalDomain.Point → ℝ) (t : ℝ) : ℝ :=
  ∫ y in (0 : ℝ)..1, (intervalDomainLift (u t) y) ^ q
def intervalDomainPowerDeriv
    (q : ℝ) (u : ℝ → intervalDomain.Point → ℝ) (t y : ℝ) : ℝ :=
  q * (intervalDomainLift (u t) y) ^ (q - 1) *
    deriv (fun r : ℝ => intervalDomainLift (u r) y) t
end
end Chemotaxis.Paper2
end


