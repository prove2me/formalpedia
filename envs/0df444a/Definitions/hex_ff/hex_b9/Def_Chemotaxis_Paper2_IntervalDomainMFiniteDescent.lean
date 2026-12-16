-- Prove2me | Definitions.hex_ff.hex_b9.Def_Chemotaxis_Paper2_IntervalDomainMFiniteDescent
-- name    : Chemotaxis_Paper2_IntervalDomainMFiniteDescent
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:14:13.996966+00:00
-- url     : https://prove2.me/theorems/ffb90308-8913-555a-a87d-dba2b68a503c
-- title:
--   Weighted integrals and recursive coefficients for a finite exponent descent
-- statement:
--   Work on the unit interval $[0,1]$. Let $u,v$ be time-dependent profiles on $[0,1]$, extended by $0$ outside $[0,1]$ when derivatives in $x$ are taken, and write $u_x,v_x$ for these spatial derivatives at time $t$. Let $p$ be a parameter vector with $\beta>0$ and $\mu>0$, where $\beta$ is the exponent of the signal weight $(1+v)^{-\beta}$ and $\mu$ is the degradation rate in the elliptic equation for $v$. Put $\Theta(s)=s^s(1+s)^{-(1+s)}$. Integrals are interval integrals over $(0,1)$, and powers of $u$ are meant for positive $u$.
--
--   Two integrals are defined for real exponents $r$, $\eta$ and a weight exponent $\sigma$,
--   $$
--   G_{r,\eta}(t)=\int_0^1 u^{r}\,|v_x|^{2}\,(1+v)^{-\eta}\,dx,\qquad
--   A_{r,\sigma}(t)=\int_0^1 u^{r-1}\,|u_x|\,|v_x|\,(1+v)^{-\sigma}\,dx ,
--   $$
--   all evaluated at $u(t,\cdot)$ and $v(t,\cdot)$. The first is a weighted square of the signal gradient and the second is an absolute mixed term of the type produced by the elliptic multiplier.
--
--   Several coefficients are defined for a target exponent $q$, a starting exponent $r_0$, a parameter $\varepsilon>0$ and a starting coefficient $C_0$. A single recursive step sends a pair of an exponent $r$ and a coefficient $C$ to the coefficient
--   $$
--   \frac{(C\,r/\beta)^2}{4\varepsilon}.
--   $$
--   The lower-order coefficient attached to a coefficient $C$ is
--   $$
--   C\,\frac{\mu\,\Theta(\beta-1)}{\beta}.
--   $$
--   The doubling exponents are
--   $$
--   r_k=q+2^k\,(r_0-q),\qquad k\ge0,
--   $$
--   the iterated coefficients are defined by $C_{k+1}=\dfrac{(C_k\, r_k/\beta)^2}{4\varepsilon}$ for $k\ge0$, and the accumulated lower-order coefficients by
--   $$
--   L_0=0,\qquad L_{k+1}=L_k+C_k\,\frac{\mu\,\Theta(\beta-1)}{\beta}.
--   $$
--   No auxiliary lemmas are stated in the bundle, and the definitions carry no inequalities.
--
--   The bundle fixes the two weighted integrals that arise when a mixed gradient term is absorbed through an elliptic multiplier, and the exact recursions for the exponents $r_k$, the coefficients $C_k$ and the accumulated lower-order constants $L_k$.
-- source:
--   Chemotaxis/Paper2/IntervalDomainMFiniteDescent.lean, lines 24-819, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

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
/-- Weighted `v_x` square appearing in the exponent descent. -/
def descentVGradient
    (r eta : ℝ) (u v : ℝ → intervalDomain.Point → ℝ) (t : ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..1,
    intervalDomainLift (u t) x ^ r *
      |deriv (intervalDomainLift (v t)) x| ^ 2 *
      (1 + intervalDomainLift (v t) x) ^ (-eta)
/-- Absolute mixed term produced by the elliptic multiplier. -/
def descentMixed
    (r beta : ℝ) (u v : ℝ → intervalDomain.Point → ℝ) (t : ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..1,
    intervalDomainLift (u t) x ^ (r - 1) *
      |deriv (intervalDomainLift (u t)) x| *
      |deriv (intervalDomainLift (v t)) x| *
      (1 + intervalDomainLift (v t) x) ^ (-beta)
/-- A complete recursive step: `r` is replaced by `2r-pExp`; the lower
`r`-moment is bounded by the target `pExp`-moment plus the unit volume. -/
def descentNextCoeff (p : CM2Params) (r C eps : ℝ) : ℝ :=
  (C * (r / p.β)) ^ 2 / (4 * eps)
def descentLowerCoeff (p : CM2Params) (C : ℝ) : ℝ :=
  C * (p.μ * Theta_beta (p.β - 1) / p.β)
def doublingExponent (pExp r0 : ℝ) (k : ℕ) : ℝ :=
  pExp + (2 : ℝ) ^ k * (r0 - pExp)
def iteratedDescentCoeff
    (p : CM2Params) (pExp r0 eps C0 : ℝ) : ℕ → ℝ
  | 0 => C0
  | k + 1 => descentNextCoeff p (doublingExponent pExp r0 k)
      (iteratedDescentCoeff p pExp r0 eps C0 k) eps
def accumulatedDescentLower
    (p : CM2Params) (pExp r0 eps C0 : ℝ) : ℕ → ℝ
  | 0 => 0
  | k + 1 => accumulatedDescentLower p pExp r0 eps C0 k +
      descentLowerCoeff p (iteratedDescentCoeff p pExp r0 eps C0 k)
end Chemotaxis.Paper2.IntervalDomainM
end
end


