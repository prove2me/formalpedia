-- Prove2me | Definitions.hex_48.hex_fa.Def_Chemotaxis_Paper2_IntervalBFormTruncatedSources
-- name    : Chemotaxis_Paper2_IntervalBFormTruncatedSources
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T23:34:08.180786+00:00
-- url     : https://prove2.me/theorems/48fa7b47-7c40-583b-800a-e000f18157f0
-- title:
--   Truncated Neumann mild equation
-- statement:
--   On $I=[0,1]$, let $S_N$ be the full Neumann heat semigroup, let $K_N$ be the conjugate kernel operator acting on the flux, and let $v[w_+]$ be the Neumann resolver evaluated on the positive part $w_+=\max\{w,0\}$. With interval profiles extended in the kernel formulas, the truncated flux and local logistic source are
--   $$
--   Q_+(w)=\frac{w_+\,\partial_x v[w_+]}{1+v[w_+]},\qquad F_+(r)=r\bigl(a-b(r_+)^\alpha\bigr).
--   $$
--   The lifted source is obtained by applying $F_+$ pointwise to the extended profile. The Duhamel map combines $S_N(t)u_0$, the conjugate convolution of $Q_+(u)$ with multiplier $-\chi_0$, and the heat convolution of the lifted source. A truncated mild solution agrees with this map for every $0<t\le T$ and every $x\in I$.
--
--   These definitions specify the truncated fixed-point equation while retaining the signed prefactor $r$ in the logistic source.
-- source:
--   Chemotaxis/Paper2/IntervalBFormTruncatedSources.lean, lines 30-70, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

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
open Filter Topology Set MeasureTheory
open scoped Topology
open Chemotaxis.IntervalDomain (intervalDomain intervalDomainLift intervalDomainPoint intervalMeasure)
open Chemotaxis.IntervalNeumannFullKernel (intervalFullSemigroupOperator)
open Chemotaxis.IntervalConjugateDuhamelMap (IntervalConjugateMildSolution intervalConjugateKernelOperator)
open Chemotaxis.PDE (intervalNeumannResolverR)
open Chemotaxis.Paper2
noncomputable section
namespace Chemotaxis.Paper2.BFormPositiveDatumNegPart
/-- Faithful truncated chemotaxis flux for the cron2 route:
the original flux with only the leading `u` factor replaced by `u_+`. -/
def truncatedChemFluxLifted (p : CM2Params)
    (w : intervalDomainPoint → ℝ) : ℝ → ℝ :=
  fun y =>
    positivePart (intervalDomainLift w y)
        * resolverGradReal p (fun x => positivePart (w x)) y
      / (1 + intervalDomainLift
          (intervalNeumannResolverR p (fun x => positivePart (w x))) y) ^ p.β
/-- A nonnegative-friendly local logistic source.  The precise analytic
one-sided estimate is part of the weak-energy certificate below. -/
def truncatedLogisticLocal (p : CM2Params) (r : ℝ) : ℝ :=
  r * (p.a - p.b * (positivePart r) ^ p.α)
/-- Lifted truncated logistic source. -/
def truncatedLogisticLifted (p : CM2Params)
    (w : intervalDomainPoint → ℝ) : ℝ → ℝ :=
  fun y => truncatedLogisticLocal p (intervalDomainLift w y)
/-- Truncated B-form mild map, with `Q(u)` replaced by `Q(u_+)`. -/
def truncatedConjugateDuhamelMap (p : CM2Params)
    (u₀ : intervalDomainPoint → ℝ)
    (u : ℝ → intervalDomainPoint → ℝ)
    (t : ℝ) (x : intervalDomainPoint) : ℝ :=
  intervalFullSemigroupOperator t (intervalDomainLift u₀) x.1
    + (-p.χ₀) * (∫ s in (0 : ℝ)..t,
        intervalConjugateKernelOperator (t - s)
          (truncatedChemFluxLifted p (u s)) x.1)
    + ∫ s in (0 : ℝ)..t,
        intervalFullSemigroupOperator (t - s)
          (truncatedLogisticLifted p (u s)) x.1
/-- Fixed-point predicate for the truncated B-form construction. -/
def TruncatedConjugateMildSolution (p : CM2Params) (T : ℝ)
    (u₀ : intervalDomainPoint → ℝ)
    (u : ℝ → intervalDomainPoint → ℝ) : Prop :=
  ∀ t, 0 < t → t ≤ T → ∀ x : intervalDomainPoint,
    u t x = truncatedConjugateDuhamelMap p u₀ u t x
end Chemotaxis.Paper2.BFormPositiveDatumNegPart
end
end


