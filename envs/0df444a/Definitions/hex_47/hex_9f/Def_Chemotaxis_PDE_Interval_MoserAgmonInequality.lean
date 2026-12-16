-- Prove2me | Definitions.hex_47.hex_9f.Def_Chemotaxis_PDE_Interval_MoserAgmonInequality
-- name    : Chemotaxis_PDE_Interval_MoserAgmonInequality
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:14:04.9197+00:00
-- url     : https://prove2.me/theorems/479fef37-7acd-5587-b669-c68b31d9669b
-- title:
--   Absorbed interpolation condition, absorption constant and terminal-window power bound
-- statement:
--   Let $u:\mathbb R\times[0,1]\to\mathbb R$ be a time-dependent profile and let $T,\rho,p_0$ be real numbers. Powers are real powers. Three objects are defined in this bundle. No lemma is stated.
--
--   The absorbed interpolation condition for $u$ on $(0,T)$ with shift $\rho$ above $p_0$ states that for every $q\ge p_0$ and every $\varepsilon>0$ there is a constant $C_\varepsilon$ such that for every $t\in(0,T)$
--   $$
--   \int_0^1 u(t,x)^{q+\rho}\,dx\,\le\,\varepsilon\int_0^1\Bigl|\partial_x\bigl(u(t,\cdot)^{q/2}\bigr)(x)\Bigr|^2dx+C_\varepsilon ,
--   $$
--   where $\partial_x(u(t,\cdot)^{q/2})$ is the derivative of the zero extension of $y\mapsto u(t,y)^{q/2}$. The constant $C_\varepsilon$ may depend on $q$ and $\varepsilon$ but not on $t$.
--
--   The absorption constant is a function of real numbers $M,p,p_0,\rho,\varepsilon$. Put
--   $$
--   \theta=\frac{p-p_0}{p},\quad \alpha=\frac{p+\rho-p_0}{p},\quad \eta=\frac{\theta+\alpha}{2},\quad c_2=2\sqrt{M\cdot\frac{M}{\varepsilon}},\quad c=2M+c_2,
--   $$
--   $$
--   B_0=(4c+1)^{\frac1{1-\eta}},\qquad B=\max(1,B_0).
--   $$
--   The constant is
--   $$
--   M\,B^{\alpha}.
--   $$
--
--   The terminal-window power bound is defined for a bounded spatial domain $\Omega$ with its integral functional $\int_\Omega$, a real exponent $q$, a horizon $T$ and a time-dependent profile $u$ on $\Omega$. It states that for every $s$ with $0<s<T$ there is a constant $C$ such that for every $t$ with $s\le t<T$
--   $$
--   \int_\Omega u(t,x)^q\,dx\le C .
--   $$
--   The constant $C$ may depend on $s$ but not on $t$.
--
--   These definitions fix the form of an absorbed interpolation estimate in which a higher power integral is controlled by a small multiple of the Moser gradient energy plus a constant, an explicit expression for an absorption constant in terms of a bound $M$, the exponents $p,p_0,\rho$ and the absorption parameter $\varepsilon$, and the notion of an $L^q$ bound that is uniform on every window that starts at a positive time and ends at the horizon. They state conditions and a formula only and no result about any particular profile.
-- source:
--   Chemotaxis/PDE/Interval/MoserAgmonInequality.lean, lines 68-684, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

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
open MeasureTheory Set Filter Topology
open Chemotaxis.IntervalDomain
open Chemotaxis.Paper2
open scoped Interval
noncomputable section
namespace Chemotaxis.IntervalDomainExistence.MoserAgmonInequality
def AgmonAbsorbedInterpolationBefore
    (u : ℝ → intervalDomain.Point → ℝ) (T rho p0 : ℝ) : Prop :=
  ∀ pExp, p0 ≤ pExp → ∀ eps > 0, ∃ Ceps : ℝ, ∀ t, 0 < t → t < T →
    intervalDomain.integral (fun x => (u t x) ^ (pExp + rho)) ≤
      eps * intervalDomain.integral (fun x =>
        (intervalDomain.gradNorm
          (fun y => (u t y) ^ (pExp / 2)) x) ^ 2) +
      Ceps
def scalarSeedAgmonAbsorbConstant
    (M p p0 rho eps : ℝ) : ℝ :=
  let theta : ℝ := (p - p0) / p
  let alpha : ℝ := (p + rho - p0) / p
  let eta : ℝ := (theta + alpha) / 2
  let c2 : ℝ := 2 * Real.sqrt (M * (M / eps))
  let c : ℝ := 2 * M + c2
  let B0 : ℝ := (4 * c / 1 + 1) ^ (1 / (1 - eta))
  let B : ℝ := max 1 B0
  M * B ^ alpha
/-- Uniform power control after every fixed positive anchor time. -/
def LpPowerBoundedOnTerminalWindow
    (D : BoundedDomainData) (pExp T : ℝ)
    (u : ℝ → D.Point → ℝ) : Prop :=
  ∀ s, 0 < s → s < T → ∃ C,
    ∀ t, s ≤ t → t < T →
      D.integral (fun x => (u t x) ^ pExp) ≤ C
end Chemotaxis.IntervalDomainExistence.MoserAgmonInequality
end
end


