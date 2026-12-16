-- Prove2me | Definitions.hex_c9.hex_82.Def_Chemotaxis_Paper2_IntervalDomainMLpTimeLeibniz
-- name    : Chemotaxis_Paper2_IntervalDomainMLpTimeLeibniz
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:17:19.97242+00:00
-- url     : https://prove2.me/theorems/c9824dab-45da-519b-8a7c-4605f44235fa
-- title:
--   Positivity of Classical Solutions of the General-Exponent Chemotaxis System on the Unit Interval
-- statement:
--   Fix a parameter set with $\alpha,\gamma,m,\mu,\nu>0$, $a,b,\beta\ge0$ and $\chi_0\in\mathbb R$. A positive classical solution on $(0,T)$ of the general-exponent system on $[0,1]$ is a pair $(u,v)$ with $T>0$, $u>0$ and $v\ge0$ on $(0,T)\times[0,1]$, having the classical spatial and temporal regularity on the unit interval, satisfying for $0<t<T$ and $0<x<1$ $$\partial_tu=\partial_{xx}u-\chi_0\,\partial_x\!\left(\frac{u^{m}\,\partial_xv}{(1+v)^{\beta}}\right)+u\,(a-b\,u^{\alpha}),\qquad 0=\partial_{xx}v-\mu v+\nu u^{\gamma},$$ and satisfying the homogeneous Neumann conditions at $x=0$ and $x=1$.
--
--   This bundle defines no new objects. It states one auxiliary fact. For every such classical solution on $(0,T)$ one has $$u(t,x)>0\qquad\text{for all }0<t<T\text{ and all }x\in[0,1].$$ The statement is the positivity requirement contained in the notion of classical solution.
--
--   The fact records that the density of a classical solution of the general-exponent system is strictly positive at every time in $(0,T)$ and at every point of the closed interval, including both endpoints. Strict positivity is what allows real powers $u^q$ of arbitrary exponent to be formed and to be positive.
-- source:
--   Chemotaxis/Paper2/IntervalDomainMLpTimeLeibniz.lean, lines 25-30, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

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
namespace Chemotaxis.Paper2.IntervalDomainM
noncomputable section
theorem u_pos
    {p : CM2Params} {T t : ℝ} {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ht0 : 0 < t) (htT : t < T) (x : intervalDomain.Point) :
    0 < u t x :=
  hsol.2.2.1 t x ht0 htT
end
end Chemotaxis.Paper2.IntervalDomainM
end


