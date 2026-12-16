-- Prove2me | Definitions.hex_f0.hex_f2.Def_Chemotaxis_Paper2_IntervalDomainSharpCrossDiffusionBootstrap
-- name    : Chemotaxis_Paper2_IntervalDomainSharpCrossDiffusionBootstrap
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:03:33.44096+00:00
-- url     : https://prove2.me/theorems/f0f2c838-8564-5444-911f-cd0dfa06da8b
-- title:
--   Explicit coefficient in the sharp cross-diffusion estimate
-- statement:
--   Work with the parameters $\gamma,\mu,\nu>0$ and $\beta\ge0$ of the system. Put $\Theta(s)=s^s(1+s)^{-(1+s)}$. For an exponent $q>1$ let $C_Y(q)>0$ denote the fixed Young constant for the elliptic source, namely a constant, depending only on $\mu,\nu,q$, for which the inequality $\nu A B^{q-1}\le \frac{\mu}{2}B^{q}+C_Y(q)A^{q}$ holds for all $A,B\ge0$. For $q\le1$ this constant is set equal to $1$. The weighted gradient constant is
--   $$
--   K_W(q)=\mu^{\,q}\cdot\frac{2\,C_Y(q)}{\mu}.
--   $$
--
--   The bundle defines one coefficient. For a population exponent $P>0$ and a parameter $\varepsilon>0$ put
--   $$
--   q=\frac{P+\gamma}{\gamma},\qquad r=\frac{P+\gamma}{P},\qquad \beta_2=2\beta-1 .
--   $$
--   The sharp cross-diffusion coefficient is
--   $$
--   \mathcal K(P,\varepsilon)=\frac{1}{4\varepsilon}\left(\frac1r+\frac{\Theta(\beta_2)^{\,q}\,K_W(q)}{q}\right).
--   $$
--   It depends only on the parameters, on $P$ and on $\varepsilon$, and not on any solution or on a time horizon. No auxiliary lemmas are stated in the bundle, and no inequality involving this coefficient is asserted.
--
--   The bundle provides this explicit, solution-independent and horizon-independent constant, which is declared for the cross-diffusion estimate whose growth exponent equals $\gamma$. The bundle itself states no estimate that uses it.
-- source:
--   Chemotaxis/Paper2/IntervalDomainSharpCrossDiffusionBootstrap.lean, lines 110-119, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_31.hex_eb.Def_Chemotaxis_Paper2_IntervalDomainWeightedGradientEstimate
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
open MeasureTheory Set
open scoped Topology Interval
noncomputable section
namespace Chemotaxis.Paper2
/-- Explicit coefficient in the sharp `rho = gamma` cross-diffusion
estimate.  It is independent of the solution and its time horizon. -/
def intervalDomainSharpCrossDiffusionConstant
    (p : CM2Params) (pExp eps : ℝ) : ℝ :=
  let q : ℝ := (pExp + p.γ) / p.γ
  let r : ℝ := (pExp + p.γ) / pExp
  let beta2 : ℝ := 2 * p.β - 1
  (1 / (4 * eps)) *
    (1 / r + (Theta_beta beta2) ^ q *
      intervalDomainWeightedGradientConstant p q / q)
end Chemotaxis.Paper2
end
end


