-- Prove2me | Definitions.hex_4b.hex_86.Def_Chemotaxis_Paper2_IntervalDomainL2UEnergyUniform
-- name    : Chemotaxis_Paper2_IntervalDomainL2UEnergyUniform
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:50:14.653934+00:00
-- url     : https://prove2.me/theorems/4b860c0c-0595-521c-9dd1-28e8a2c906f6
-- title:
--   Explicit comparison constants for the resolvent-based chemotactic flux on the unit interval
-- statement:
--   Let the model parameters contain $\mu>0$, $\nu>0$, $\gamma>0$ and $\beta\ge0$. The Neumann Laplacian on $(0,1)$ has eigenvalues $\lambda_k=k^2\pi^2$ for $k=0,1,2,\dots$. Define the resolvent weight and the gradient resolvent weight
--   $$
--   w_k=\frac1{\mu+\lambda_k},\qquad w_k^{\rm g}=\frac{k\pi}{\mu+\lambda_k},
--   $$
--   and the two numbers
--   $$
--   A_{\rm v}=\Bigl(\sum_{k\ge0} w_k^{2}\Bigr)^{1/2},\qquad A_{\rm g}=\Bigl(\sum_{k\ge0}\bigl(w_k^{\rm g}\bigr)^{2}\Bigr)^{1/2}.
--   $$
--
--   Four real-valued functions are defined in this bundle and no lemma is stated. For real numbers $M$ and $\delta$ they are
--   $$
--   F(M)=A_{\rm g}\cdot 2\,\nu M^{\gamma},
--   $$
--   $$
--   C_{\rm g}(\delta,M)=4A_{\rm g}^{2}\,\Bigl(\nu\gamma\bigl(\delta^{\gamma-1}+M^{\gamma-1}\bigr)\Bigr)^{2},\qquad
--   C_{\rm v}(\delta,M)=4A_{\rm v}^{2}\,\Bigl(\nu\gamma\bigl(\delta^{\gamma-1}+M^{\gamma-1}\bigr)\Bigr)^{2},
--   $$
--   $$
--   C_{\rm f}(\delta,M)=3\Bigl(F(M)^{2}+M^{2}\,C_{\rm g}(\delta,M)+\bigl(M\,F(M)\,\beta\bigr)^{2}\,C_{\rm v}(\delta,M)\Bigr).
--   $$
--   They are called the gradient sup constant $F$, the uniform static gradient-control constant $C_{\rm g}$, the uniform static value-control constant $C_{\rm v}$ and the flux constant $C_{\rm f}$. All of them depend only on the model parameters, on $\delta$ and on $M$, and none depends on a time variable.
--
--   The bundle fixes explicit constants built from the $\ell^2$ norms of the resolvent weights, the parameters $\nu,\gamma,\beta$, a lower level $\delta$ and an upper level $M$. They are designated as time-independent gradient, value and flux comparison constants for densities with values between $\delta$ and $M$. No inequality involving these constants is stated here.
-- source:
--   Chemotaxis/Paper2/IntervalDomainL2UEnergyUniform.lean, lines 41-58, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_1c.hex_18.Def_Chemotaxis_PDE_Interval_IntervalNeumannEllipticResolverR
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
open MeasureTheory intervalIntegral
open Chemotaxis.IntervalDomain
open Chemotaxis.PDE
open scoped Topology BigOperators
namespace Chemotaxis.Paper2
noncomputable section
/-- Explicit τ-independent gradient sup constant `Fg(M)` (piece 1). -/
def FgQuant (p : CM2Params) (M : ℝ) : ℝ :=
  Real.sqrt (∑' k : ℕ, (intervalNeumannResolverGradWeight p k) ^ 2) * (2 * (p.ν * M ^ p.γ))
/-- Explicit τ-independent uniform static gradient-control constant `Cgrad(δ,M)`. -/
def CgradQuant (p : CM2Params) (δ M : ℝ) : ℝ :=
  (Real.sqrt (∑' k : ℕ, (intervalNeumannResolverGradWeight p k) ^ 2)) ^ 2 * 4 *
    (p.ν * (p.γ * (δ ^ (p.γ - 1) + M ^ (p.γ - 1)))) ^ 2
/-- Explicit τ-independent uniform static value-control constant `Cval(δ,M)`. -/
def CvalQuant (p : CM2Params) (δ M : ℝ) : ℝ :=
  (Real.sqrt (∑' k : ℕ, (intervalNeumannResolverWeight p k) ^ 2)) ^ 2 * 4 *
    (p.ν * (p.γ * (δ ^ (p.γ - 1) + M ^ (p.γ - 1)))) ^ 2
/-- Explicit τ-independent flux constant `Cflux(δ,M) = 3·(Fg² + M²·Cgrad + (M·Fg·β)²·Cval)`. -/
def CfluxQuant (p : CM2Params) (δ M : ℝ) : ℝ :=
  3 * ((FgQuant p M)^2 + M^2 * CgradQuant p δ M +
    (M * FgQuant p M * p.β)^2 * CvalQuant p δ M)
end
end Chemotaxis.Paper2
end


