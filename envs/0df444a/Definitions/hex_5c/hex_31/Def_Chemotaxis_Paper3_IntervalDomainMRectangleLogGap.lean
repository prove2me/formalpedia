-- Prove2me | Definitions.hex_5c.hex_31.Def_Chemotaxis_Paper3_IntervalDomainMRectangleLogGap
-- name    : Chemotaxis_Paper3_IntervalDomainMRectangleLogGap
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T22:14:15.215851+00:00
-- url     : https://prove2.me/theorems/5c314e8d-2ebe-5c4c-af8e-8dde301fe355
-- title:
--   Weighted logarithmic rectangle fields for general $m$ on the unit interval
-- statement:
--   Let $u\colon\mathbb R\times[0,1]\to\mathbb R$, and let $q,u_*\in\mathbb R$ be a weight and a reference level. The parameters satisfy $N\in\mathbb N$ with $N>0$, $\alpha,\gamma,m,\mu,\nu>0$, $a,b,\beta\ge 0$, and $\chi_0\in\mathbb R$. At each $t\in\mathbb R$, set $U=\max\{u_*,\sup_{x\in[0,1]}u(t,x)\}$ and $L=\min\{u_*,\inf_{x\in[0,1]}u(t,x)\}$. Thus the upper level is clamped from below and the lower level from above. Set $D=\nu(U^\gamma-L^\gamma)$. The gradient oscillation coefficient for the resolvent of $\mu-\partial_{xx}$ with homogeneous Neumann boundary conditions is $C=2\bigl(\sum_{k=0}^{\infty}(k\pi/(\mu+k^2\pi^2))^2\bigr)^{1/2}$, where $k^2\pi^2$ are the Neumann eigenvalues and $\pi^2$ is the first positive eigenvalue. The upper, lower, and gap fields are defined by
--   $$
--   \begin{aligned}
--   F_+ &= a-bU^\alpha+\chi_0 q U^{m-1}\bigl(D+\beta(CD)^2\bigr),\\
--   F_- &= a-bL^\alpha-\chi_0 q L^{m-1}D,\\
--   F_{\mathrm{gap}} &= F_+-F_-.
--   \end{aligned}
--   $$
--
--   The fields $F_+$ and $F_-$ supply the expressions used for the upper and lower logarithmic slope bounds of the clamped rectangle. Their difference supplies the corresponding expression for the logarithmic gap, with the squared resolvent gradient term entering only through the upper field.
-- source:
--   Chemotaxis/Paper3/IntervalDomainMRectangleLogGap.lean, lines 49-74, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_45.hex_17.Def_Chemotaxis_Paper3_IntervalDomainRectangleLogGap
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.Field.GeomSum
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
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Ring.InfiniteSum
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
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.MulExpNegMulSq
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Dist
import Mathlib.Logic.Equiv.Nat
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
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
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Topology.MetricSpace.Pseudo.Basic
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Topology.Sequences
import Mathlib.Topology.TietzeExtension
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Topology.UniformSpace.UniformApproximation

set_option maxSynthPendingDepth 3

section
open Chemotaxis.Paper2
open Filter Set Topology
open Chemotaxis.IntervalDomain Chemotaxis.Paper2
namespace Chemotaxis.Paper3
noncomputable section
/-- Weighted upper general-`m` logarithmic rectangle vector field. -/
def intervalDomainM_rectangleUpperLogSlopeBound_with_weight
    (p : CM2Params) (q uStar : ℝ)
    (u : ℝ → intervalDomainPoint → ℝ) (t : ℝ) : ℝ :=
  let U := intervalDomain_clampedUpper uStar u t
  let L := intervalDomain_clampedLower uStar u t
  p.a - p.b * U ^ p.α +
    p.χ₀ * q * U ^ (p.m - 1) * (p.ν * (U ^ p.γ - L ^ p.γ) +
      p.β * (unitIntervalResolverGradientOscillationConstant p *
        (p.ν * (U ^ p.γ - L ^ p.γ))) ^ 2)
/-- Weighted lower general-`m` logarithmic rectangle vector field. -/
def intervalDomainM_rectangleLowerLogSlopeBound_with_weight
    (p : CM2Params) (q uStar : ℝ)
    (u : ℝ → intervalDomainPoint → ℝ) (t : ℝ) : ℝ :=
  let U := intervalDomain_clampedUpper uStar u t
  let L := intervalDomain_clampedLower uStar u t
  (-p.χ₀ * q) * L ^ (p.m - 1) * p.ν * (U ^ p.γ - L ^ p.γ) +
    p.a - p.b * L ^ p.α
/-- Combined weighted general-`m` log-gap vector field. -/
def intervalDomainM_rectangleLogGapSlopeBound_with_weight
    (p : CM2Params) (q uStar : ℝ)
    (u : ℝ → intervalDomainPoint → ℝ) (t : ℝ) : ℝ :=
  intervalDomainM_rectangleUpperLogSlopeBound_with_weight p q uStar u t -
    intervalDomainM_rectangleLowerLogSlopeBound_with_weight p q uStar u t
end
end Chemotaxis.Paper3
end


