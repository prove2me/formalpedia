-- Prove2me | Definitions.hex_fc.hex_84.Def_Chemotaxis_Paper2_IntervalBFormInitialTrace
-- name    : Chemotaxis_Paper2_IntervalBFormInitialTrace
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T23:34:05.849256+00:00
-- url     : https://prove2.me/theorems/fc84a787-7c29-5561-b353-a4d6cfb843f0
-- title:
--   Square-root Duhamel bound for the Neumann chemotactic flux
-- statement:
--   Let $G_\tau(z)=(4\pi\tau)^{-1/2}\exp(-z^2/(4\tau))$ for $\tau>0$ and $z\in\mathbb R$. The heat kernel on $[0,1]$ with homogeneous Neumann boundary conditions is the full period-two sum $K_N(\tau,x,y)=\sum_{k\in\mathbb Z}\bigl(G_\tau(x-y+2k)+G_\tau(x+y+2k)\bigr)$, evaluated for real $x$ and $y$. For a spatial source $Q$, define $B(\tau)Q(x)=-\int_0^1\partial_y K_N(\tau,x,y)Q(y)\,dy$, with spatial integration against Lebesgue measure restricted to $[0,1]$. The nonnegative heat-gradient constant is $1/\sqrt\pi$.
--
--   Let $t,T\in\mathbb R$ satisfy $0<t\le T$, and let $q\colon\mathbb R^2\to\mathbb R$ be such that $q(s,\cdot)$ is Lebesgue integrable on $[0,1]$ for every $s\in\mathbb R$. If $C\ge0$ and $|q(s,y)|\le C$ for every $s,y\in\mathbb R$, then for every $x\in\mathbb R$ the bound is
--   $$
--   \left|\int_0^t B(t-s)q(s,\cdot)(x)\,ds\right|\le\frac{2\sqrt T}{\sqrt\pi}\,C.
--   $$
--   The time integral is understood to be zero when its integrand is not Lebesgue integrable on $[0,t]$. The corresponding estimate for a time-integrable integrand at the given $x$ requires the spatial integrability and pointwise bound only for $0<s\le T$, with the pointwise bound still imposed for every real $y$.
--
--   The auxiliary kernel facts distinguish the negative derivative contribution of the direct Gaussian images from the positive derivative contribution of the reflected images. For each $\tau>0$ and $x\in\mathbb R$, the Gaussian derivatives admit a summable lattice majorant on the unit windows $|z-(x+2k)|\le1$. The function $y\mapsto\partial_y K_N(\tau,x,y)$ is continuous on $[0,1]$, and its absolute integral there is at most $1/\sqrt{\pi\tau}$. Thus the single-time operator estimate is $|B(\tau)Q(x)|\le M/\sqrt{\pi\tau}$ for every $x\in\mathbb R$ whenever $Q$ is integrable on $[0,1]$ and $|Q(y)|\le M$ for every real $y$. The auxiliary time weight $(t-s)^{-1/2}$, interpreted as a real power, is integrable on the interval with endpoints $0$ and $t$ for every real $t$. Its integral from $0$ to $t$ equals $2\sqrt t$ when $t\ge0$.
--
--   The estimate quantifies the square-root time factor in the Neumann Duhamel contribution of a bounded chemotactic flux. The singular weight at $s=t$ produces this factor in the time-integrable case, while the zero convention gives a bound without asserting time integrability.
-- source:
--   Chemotaxis/Paper2/IntervalBFormInitialTrace.lean, lines 151-168, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_6a.hex_93.Def_Chemotaxis_Paper2_IntervalConjugateDuhamelMap
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.MulExpNegMulSq
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Logic.Equiv.Nat
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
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
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.MetricSpace.Pseudo.Basic
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Topology.Sequences
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Topology.UniformSpace.UniformApproximation

set_option maxSynthPendingDepth 3

section
open Chemotaxis.PDE
open MeasureTheory Filter Topology Set
open scoped BigOperators
open Chemotaxis.IntervalDomain (intervalDomain intervalDomainLift intervalDomainPoint intervalMeasure)
open Chemotaxis.IntervalGradientDuhamelMap (chemFluxLifted logisticLifted)
open Chemotaxis.IntervalConjugateDuhamelMap (intervalConjugateDuhamelMap intervalConjugateKernelOperator)
open Chemotaxis.HeatKernelGradientEstimates (heatGradientLinftyLinftyConstant heatGradientLinftyLinftyConstant_nonneg)
open Chemotaxis.Paper2
noncomputable section
namespace Chemotaxis.Paper2.BFormInitialTrace
/-- B-form Duhamel `√T` bound with the time integrability discharged by
`integral_undef` when the interval-integrability obligation is absent. -/
theorem conjugateDuhamel_sup_bound_of_integrable_sources
    {t T : ℝ} (ht : 0 < t) (htT : t ≤ T) {q : ℝ → ℝ → ℝ}
    (hq_int : ∀ s, Integrable (q s) (intervalMeasure 1))
    {Cq : ℝ} (hCq : 0 ≤ Cq) (hq_sup : ∀ s y, |q s y| ≤ Cq) (x : ℝ) :
    |∫ s in (0:ℝ)..t, intervalConjugateKernelOperator (t - s) (q s) x|
      ≤ heatGradientLinftyLinftyConstant * (2 * Real.sqrt T) * Cq := by
  by_cases hB_int : IntervalIntegrable
      (fun s : ℝ => intervalConjugateKernelOperator (t - s) (q s) x)
      volume 0 t
  · exact Chemotaxis.IntervalConjugateDuhamelMap.conjugateDuhamel_sup_bound
      ht htT (fun s _ _ => hq_int s) hCq (fun s _ _ => hq_sup s) x hB_int
  · rw [intervalIntegral.integral_undef hB_int, abs_zero]
    exact mul_nonneg
      (mul_nonneg heatGradientLinftyLinftyConstant_nonneg
        (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (Real.sqrt_nonneg T)))
      hCq
end Chemotaxis.Paper2.BFormInitialTrace
end
end


