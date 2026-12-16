-- Prove2me | Definitions.hex_5e.hex_4a.Def_Chemotaxis_Paper2_IntervalDomainMWeightedGradient
-- name    : Chemotaxis_Paper2_IntervalDomainMWeightedGradient
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:17:23.019967+00:00
-- url     : https://prove2.me/theorems/5e4a4347-a227-54e1-a38e-311893667ab1
-- title:
--   Interior elliptic identity for the second derivative of the chemical concentration
-- statement:
--   Let $\alpha,\gamma,m,\mu,\nu>0$, $a,b,\beta\ge0$ and $\chi_0\in\mathbb R$. Consider a classical solution $(u,v)$ on the unit interval up to time $T>0$ of the system with nonlinear chemotactic sensitivity
--   $$
--   u_t=u_{xx}-\chi_0\Bigl(\frac{u^m\,v_x}{(1+v)^\beta}\Bigr)_x+u\,(a-b\,u^\alpha),\qquad 0=v_{xx}-\mu v+\nu u^\gamma
--   $$
--   in $0<x<1$, with homogeneous Neumann conditions for $u$ and $v$ at both endpoints, interior $C^2$ regularity in space, and $u>0$ and $v\ge0$ on $[0,1]$ for $0<t<T$. For each time $t$ let $\widetilde u(t,\cdot)$ and $\widetilde v(t,\cdot)$ be the extensions by zero of the spatial slices to $\mathbb R$.
--
--   The bundle introduces no new objects. It states one auxiliary fact. For every $0<t<T$ and every $0<x<1$, the ordinary second derivative of $\widetilde v(t,\cdot)$ at $x$ satisfies
--   $$
--   \partial_{xx}\widetilde v(t,x)=\mu\,\widetilde v(t,x)-\nu\,\widetilde u(t,x)^\gamma .
--   $$
--
--   The identity rewrites the elliptic equation in terms of the zero-extended slices at interior points, so that the second derivative of the chemical concentration can be replaced by its reaction expression in calculations on the open interval.
-- source:
--   Chemotaxis/Paper2/IntervalDomainMWeightedGradient.lean, lines 25-40, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_2e.hex_dd.Def_Chemotaxis_PDE_Interval_IntervalDomain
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
theorem v_xx_eq_reaction_lift
    {p : CM2Params} {T t x : ℝ}
    {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ht0 : 0 < t) (htT : t < T) (hx0 : 0 < x) (hx1 : x < 1) :
    deriv (deriv (intervalDomainLift (v t))) x =
      p.μ * intervalDomainLift (v t) x -
        p.ν * (intervalDomainLift (u t) x) ^ p.γ := by
  let X : intervalDomain.Point := ⟨x, ⟨hx0.le, hx1.le⟩⟩
  have hXin : X ∈ intervalDomainM.inside := ⟨hx0, hx1⟩
  have hpde := hsol.pde_v ht0 htT hXin
  have hL : intervalDomainM.laplacian (v t) X =
      p.μ * v t X - p.ν * (u t X) ^ p.γ := by linarith
  have hxIcc : x ∈ Set.Icc (0 : ℝ) 1 := ⟨hx0.le, hx1.le⟩
  simpa [intervalDomainM, intervalDomainLaplacian, intervalDomainLift, hxIcc, X]
    using hL
end Chemotaxis.Paper2.IntervalDomainM
end
end


