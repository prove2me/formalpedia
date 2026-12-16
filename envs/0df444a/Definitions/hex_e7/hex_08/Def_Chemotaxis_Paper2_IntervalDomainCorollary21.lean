-- Prove2me | Definitions.hex_e7.hex_08.Def_Chemotaxis_Paper2_IntervalDomainCorollary21
-- name    : Chemotaxis_Paper2_IntervalDomainCorollary21
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:21:10.104647+00:00
-- url     : https://prove2.me/theorems/e708e216-4289-5e7a-bfd6-e38ff9a50bd6
-- title:
--   Terminal-window power bounds for chemotaxis on the unit interval
-- statement:
--   Fix a positive integer $N$ and real parameters $\alpha,\gamma,m,\mu,\nu>0$, $a,b,\beta\ge 0$, and $\chi_0\in\mathbb R$. For every $T>0$, consider a classical solution $(u,v)$ on $(0,T)\times[0,1]$ with $u>0$ and $v\ge 0$ throughout this set. At each time both spatial profiles are $C^2$ on $(0,1)$, and at each $x\in[0,1]$ both time profiles are $C^1$ on $(0,T)$. The time-derivative fields are jointly continuous on $(0,T)\times(0,1)$. The interior equations are
--
--   $$
--   \begin{aligned}
--   u_t &= u_{xx}-\chi_0\partial_x\!\left(\frac{u v_x}{(1+v)^\beta}\right)+u(a-bu^\alpha),\\
--   0 &= v_{xx}-\mu v+\nu u^\gamma.
--   \end{aligned}
--   $$
--
--   Both profiles satisfy homogeneous Neumann conditions at $0$ and $1$ for every $0<t<T$, with the spatial derivatives taken from within the interval.
--
--   Assume there exists $\rho>0$ such that for every $\varepsilon>0$ and every $q>1$ there is a constant $C_{\varepsilon,q}$ for which the following estimate holds at every $0<t<T$.
--
--   $$
--   \int_0^1\frac{u^{q-1}|u_x||v_x|}{(1+v)^\beta}\,dx
--   \le \varepsilon\int_0^1 u^{q-2}|u_x|^2\,dx
--   +C_{\varepsilon,q}\int_0^1 u^{q+\rho}\,dx.
--   $$
--
--   For the same $\rho$, assume there exist $p_0>\max\{1,\rho N/2\}$ and a constant $C_0$ such that $\int_0^1 u(t,x)^{p_0}\,dx\le C_0$ for every $0<t<T$. Then
--
--   $$
--   \forall q>1\;\forall s\in(0,T)\;\exists C\in\mathbb R\;\forall t\in[s,T)\qquad
--   \int_0^1 u(t,x)^q\,dx\le C.
--   $$
--
--   The corollary uses the cross-diffusion estimate and one uniform power bound above the stated threshold to obtain uniform bounds at every exponent $q>1$ after each fixed positive starting time. The terminal-window formulation gives a bound on each prescribed interval $[s,T)$, whereas the printed conclusion states that the upper limit of the power integral as $t\uparrow T$ is finite.
-- source:
--   Chemotaxis/Paper2/IntervalDomainCorollary21.lean, lines 29-40, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_47.hex_9f.Def_Chemotaxis_PDE_Interval_MoserAgmonInequality
import Definitions.hex_8d.hex_69.Def_Chemotaxis_Paper2_GlobalExistenceCriteria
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
open Chemotaxis.IntervalDomain
open Chemotaxis.IntervalDomainExistence.MoserAgmonInequality
noncomputable section
namespace Chemotaxis.Paper2.IntervalDomainCorollary21
/-- Paper-faithful terminal-time form of Corollary 2.1 on the unit interval.

`LpPowerBoundedOnTerminalWindow` is a concrete uniform bound on some interval
`[s,T)`, hence it implies the printed finite `limsup` conclusion. -/
def Corollary_2_1_TerminalWindow (p : CM2Params) : Prop :=
  ∀ T > 0, ∀ u v : ℝ → intervalDomain.Point → ℝ,
    IsPaper2ClassicalSolution intervalDomain p T u v →
      (∃ rho > 0, CrossDiffusionBootstrapEstimate intervalDomain p T rho u v ∧
        ∃ p0 > max 1 (rho * (p.N : ℝ) / 2),
          LpPowerBoundedBefore intervalDomain p0 T u) →
      ∀ pExp > 1,
        LpPowerBoundedOnTerminalWindow intervalDomain pExp T u
end Chemotaxis.Paper2.IntervalDomainCorollary21
end
end


