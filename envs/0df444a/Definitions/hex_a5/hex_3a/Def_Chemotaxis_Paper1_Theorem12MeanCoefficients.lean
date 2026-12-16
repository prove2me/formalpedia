-- Prove2me | Definitions.hex_a5.hex_3a.Def_Chemotaxis_Paper1_Theorem12MeanCoefficients
-- name    : Chemotaxis_Paper1_Theorem12MeanCoefficients
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T20:58:23.885146+00:00
-- url     : https://prove2.me/theorems/a53a572e-05c7-5482-bab0-f77dc8796e73
-- title:
--   Power divided differences and chemotactic perturbation coefficients
-- statement:
--   For $\beta,s,r\in\mathbb R$, the power divided difference $D_\beta$ takes the derivative value at coincident endpoints. A separate definition gives the integral coefficient $I_\beta$. The space–time coefficient is $a_\beta(t,x)=D_\beta(u(t,x),U(x))$.
--   $$
--   D_\beta(s,r)=\begin{cases}\beta s^{\beta-1}&s=r\\(s^\beta-r^\beta)/(s-r)&s\ne r\end{cases}\qquad I_\beta(s,r)=\int_0^1\beta\bigl(\tau s+(1-\tau)r\bigr)^{\beta-1}\,d\tau.
--   $$
--   The four coefficients are $b_1=mv_xu^{m-1}$, $b_2=mU'v_xa_{m-1}$, $b_3=mU^{m-1}U'$, and $b_4=U^m$. The corrected zeroth-order chemotactic coefficient before multiplication by $-\chi$ is $va_m-a_{m+\gamma}$. A further definition specifies a common bound for $|b_2|$ based on a global wave derivative bound and an absolute logarithmic derivative bound, with separate contributions for $m\ge2$ and $1<m<2$. Its formula is not fully supplied. An auxiliary fact states that the bound is nonnegative for all real inputs to its three scalar arguments.
--
--   These definitions specify the coefficients of the chemotactic perturbation equation and distinguish the bound for $|b_2|$ itself from any subsequent multiplication by $|\chi|$.
-- source:
--   Chemotaxis/Paper1/Theorem12MeanCoefficients.lean, lines 20-546, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_ae.hex_7d.Def_Chemotaxis_Paper1_TravelingWaveDefinitions
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.MulExpNegMulSq
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Order.Filter.Basic
import Mathlib.Tactic
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Topology.Order.LiminfLimsup

set_option maxSynthPendingDepth 3

section
open Chemotaxis.Paper1
noncomputable section
namespace Chemotaxis.Paper1
/-- Canonical mean-value coefficient for the real power `s ↦ s^beta`.
At coincident endpoints it is filled by the derivative value. -/
def meanCoefficient (beta s r : ℝ) : ℝ :=
  if s = r then beta * s ^ (beta - 1)
  else (s ^ beta - r ^ beta) / (s - r)
/-- The integral presentation used literally in Paper 1. -/
def integralMeanCoefficient (beta s r : ℝ) : ℝ :=
  ∫ tau : ℝ in 0..1,
    beta * (tau * s + (1 - tau) * r) ^ (beta - 1)
/-- The paper's space-time coefficient `a_beta(t,x)`. -/
def meanA (beta : ℝ) (u : ℝ → ℝ → ℝ) (U : ℝ → ℝ)
    (t x : ℝ) : ℝ :=
  meanCoefficient beta (u t x) (U x)
/-- Coefficients `b_1,...,b_4` in (5.18). -/
def fluxB1 (p : CMParams) (u v : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ :=
  p.m * deriv (v t) x * (u t x) ^ (p.m - 1)
def fluxB2 (p : CMParams) (u v : ℝ → ℝ → ℝ) (U : ℝ → ℝ)
    (t x : ℝ) : ℝ :=
  p.m * deriv U x * deriv (v t) x * meanA (p.m - 1) u U t x
def fluxB3 (p : CMParams) (U : ℝ → ℝ) (x : ℝ) : ℝ :=
  p.m * (U x) ^ (p.m - 1) * deriv U x
def fluxB4 (p : CMParams) (U : ℝ → ℝ) (x : ℝ) : ℝ :=
  (U x) ^ p.m
/-- The corrected zero-order chemotactic coefficient in (5.18), before
multiplication by `-χ`. -/
def correctedChemZeroCoefficient
    (p : CMParams) (u v : ℝ → ℝ → ℝ) (U : ℝ → ℝ)
    (t x : ℝ) : ℝ :=
  v t x * meanA p.m u U t x - meanA (p.m + p.γ) u U t x
/-- A common, honest bound for `b₂` when both a global wave derivative bound
and an absolute logarithmic derivative bound are available.  The two entries
of the inner maximum are respectively the `m ≥ 2` and `1 < m < 2` branches.
Unlike (5.24), this definition is already a bound for `|b₂|`; it does not hide
an additional power of `|χ|` in the notation. -/
def fluxB2BoundFromDerivativeData
    (p : CMParams) (M Lu Blog : ℝ) : ℝ :=
  max 0 (max
    (p.m * Lu * (M ^ p.γ) * ((p.m - 1) * M ^ (p.m - 2)))
    (p.m * M ^ (p.m + p.γ - 1) * Blog))
theorem fluxB2BoundFromDerivativeData_nonneg
    (p : CMParams) (M Lu Blog : ℝ) :
    0 ≤ fluxB2BoundFromDerivativeData p M Lu Blog :=
  le_max_left _ _
end Chemotaxis.Paper1
end
end


