-- Prove2me | Definitions.hex_6a.hex_e0.Def_Chemotaxis_Paper2_IntervalDomainMass
-- name    : Chemotaxis_Paper2_IntervalDomainMass
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:14:14.626277+00:00
-- url     : https://prove2.me/theorems/6ae07d96-1e04-5e85-8e49-8b601ab771d1
-- title:
--   Pointwise time derivative of the spatial extension of a profile
-- statement:
--   Let $u:\mathbb R\times[0,1]\to\mathbb R$ be a time-dependent profile on the unit interval. For each time $r$ write $\tilde u(r,\cdot):\mathbb R\to\mathbb R$ for the extension of $u(r,\cdot)$ by zero outside $[0,1]$.
--
--   One object is defined and no lemma is stated. The mass derivative integrand of $u$ is the function of two real variables $(s,y)$ given by
--   $$
--   m_u(s,y)=\frac{d}{dr}\,\tilde u(r,y)\Big|_{r=s},
--   $$
--   that is, the derivative at time $s$ of the map $r\mapsto\tilde u(r,y)$ at the fixed spatial point $y$. As usual for the derivative of a real function, $m_u(s,y)=0$ whenever this map is not differentiable at $s$.
--
--   This function is the integrand that arises when the total mass $\int_0^1\tilde u(t,y)\,dy$ is formally differentiated in time under the integral sign. The bundle only fixes this integrand and asserts no differentiation statement.
-- source:
--   Chemotaxis/Paper2/IntervalDomainMass.lean, lines 17-19, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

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
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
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
def intervalDomainMassTimeDerivIntegrand
    (u : ℝ → intervalDomain.Point → ℝ) (s y : ℝ) : ℝ :=
  deriv (fun r : ℝ => intervalDomainLift (u r) y) s
end
end Chemotaxis.Paper2
end


