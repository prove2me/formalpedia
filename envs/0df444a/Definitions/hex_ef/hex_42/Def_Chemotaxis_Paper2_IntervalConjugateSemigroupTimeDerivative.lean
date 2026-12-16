-- Prove2me | Definitions.hex_ef.hex_42.Def_Chemotaxis_Paper2_IntervalConjugateSemigroupTimeDerivative
-- name    : Chemotaxis_Paper2_IntervalConjugateSemigroupTimeDerivative
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T23:34:28.295925+00:00
-- url     : https://prove2.me/theorems/ef42567c-2e5e-559a-bb96-97b1ab133e12
-- title:
--   History Integrands of the Conjugate Neumann Operator
-- statement:
--   Let $g_\tau(z)=(4\pi\tau)^{-1/2}e^{-z^2/(4\tau)}$ and let $$K(\tau,x,y)=\sum_{k\in\mathbb Z}\bigl(g_\tau(x-y+2k)+g_\tau(x+y+2k)\bigr)$$ be the Neumann heat kernel of $[0,1]$. The conjugate Neumann operator is $$B(\tau)f(x)=-\int_0^1\partial_yK(\tau,x,y)\,f(y)\,dy.$$ Let $Q:\mathbb R\times\mathbb R\to\mathbb R$ be a flux field, with $Q(s,\cdot)$ the profile at time $s$.
--
--   The bundle defines two functions of real variables $r$, $s$ and $x$. The first is the propagated flux $$V_Q(r,s,x)=B(r-s)\,Q(s,\cdot)(x),$$ and the second is its ordinary second spatial derivative $$H_Q(r,s,x)=\partial_x^2\bigl[B(r-s)\,Q(s,\cdot)\bigr](x),$$ where the second derivative is taken in the variable $x$ of the function $x\mapsto B(r-s)Q(s,\cdot)(x)$ on $\mathbb R$. No auxiliary lemma is stated.
--
--   The two functions are the integrands of the past portion of a Duhamel integral and of its second spatial derivative, as functions of the observation time $r$, the history time $s$ and the position $x$. The bundle only fixes these integrands and states no property of them.
-- source:
--   Chemotaxis/Paper2/IntervalConjugateSemigroupTimeDerivative.lean, lines 129-136, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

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
import Mathlib.Topology.MetricSpace.Pseudo.Basic
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Topology.Sequences
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Topology.UniformSpace.UniformApproximation

set_option maxSynthPendingDepth 3

section
open MeasureTheory Filter Set Topology
open scoped Topology
noncomputable section
namespace Chemotaxis.Paper2
open Chemotaxis.IntervalDomain (intervalMeasure)
open Chemotaxis.IntervalNeumannFullKernel (cosineCoeffs intervalFullSemigroupOperator)
open Chemotaxis.IntervalConjugateDuhamelMap (intervalConjugateKernelOperator)
 def conjugateOldValueIntegrand
    (Q : ℝ → ℝ → ℝ) (r s x : ℝ) : ℝ :=
  intervalConjugateKernelOperator (r - s) (Q s) x
 def conjugateOldHessIntegrand
    (Q : ℝ → ℝ → ℝ) (r s x : ℝ) : ℝ :=
  deriv (fun y : ℝ => deriv
    (fun z : ℝ => intervalConjugateKernelOperator (r - s) (Q s) z) y) x
end Chemotaxis.Paper2
end
end


