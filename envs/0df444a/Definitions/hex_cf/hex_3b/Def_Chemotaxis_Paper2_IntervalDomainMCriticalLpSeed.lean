-- Prove2me | Definitions.hex_cf.hex_3b.Def_Chemotaxis_Paper2_IntervalDomainMCriticalLpSeed
-- name    : Chemotaxis_Paper2_IntervalDomainMCriticalLpSeed
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:14:12.736073+00:00
-- url     : https://prove2.me/theorems/cf3b1079-986c-5ca7-8273-934b20e22fed
-- title:
--   Signed mixed integral with an arbitrary signal weight
-- statement:
--   Work on $[0,1]$. Let $u,v$ be time-dependent profiles on $[0,1]$, fix a time $t$, and write $u=u(t,\cdot)$ and $v=v(t,\cdot)$, extended by $0$ outside $[0,1]$ when derivatives in $x$ are taken, with $u_x,v_x$ the spatial derivatives.
--
--   The bundle defines a single quantity. For real numbers $r$ (a population exponent) and $\beta$ (a signal weight exponent, arbitrary here) the signed mixed integral is
--   $$
--   \int_0^1 u(x)^{\,r-1}\,u_x(x)\,v_x(x)\,\bigl(1+v(x)\bigr)^{-\beta}\,dx ,
--   $$
--   an interval integral over $(0,1)$ with powers of $u$ meant for positive $u$. Unlike the absolute mixed integral, with $|u_x||v_x|$ in the integrand, this quantity retains the sign of the product $u_xv_x$. No auxiliary lemmas are stated in the bundle.
--
--   The bundle supplies the signed version of the mixed gradient term, with free exponents $r$ and $\beta$, as a quantity in its own right.
-- source:
--   Chemotaxis/Paper2/IntervalDomainMCriticalLpSeed.lean, lines 28-35, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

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
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Topology.Sequences
import Mathlib.Topology.TietzeExtension

set_option maxSynthPendingDepth 3

section
open Chemotaxis.Paper2
open MeasureTheory Set Filter Topology
open scoped Topology Interval
open Chemotaxis.IntervalDomain
noncomputable section
namespace Chemotaxis.Paper2.IntervalDomainM
/-- The signed mixed term with an arbitrary signal weight. -/
def descentSignedMixed
    (r beta : ℝ) (u v : ℝ → intervalDomain.Point → ℝ) (t : ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..1,
    intervalDomainLift (u t) x ^ (r - 1) *
      deriv (intervalDomainLift (u t)) x *
      deriv (intervalDomainLift (v t)) x *
      (1 + intervalDomainLift (v t) x) ^ (-beta)
end Chemotaxis.Paper2.IntervalDomainM
end
end


