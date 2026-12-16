-- Prove2me | Definitions.hex_4d.hex_f9.Def_Chemotaxis_Paper2_IntervalFullDuhamelTimeDerivativeHolder
-- name    : Chemotaxis_Paper2_IntervalFullDuhamelTimeDerivativeHolder
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T22:00:25.913758+00:00
-- url     : https://prove2.me/theorems/4df984d8-ca3e-5cc6-a866-71fc06a150be
-- title:
--   Integrands of the Neumann heat semigroup Duhamel integral and of its second spatial derivative
-- statement:
--   For $t>0$ let $S(t)$ be the full Neumann heat semigroup on $[0,1]$, acting on a function $f$ on $\mathbb R$ by
--   $$
--   (S(t)f)(x)=\int_0^1 k_t(x,y)\,f(y)\,dy,\qquad k_t(x,y)=\sum_{j\in\mathbb Z}\bigl(g_t(x-y+2j)+g_t(x+y+2j)\bigr),
--   $$
--   where $g_t(z)=(4\pi t)^{-1/2}e^{-z^2/(4t)}$ is the Gauss kernel. This is the method of images kernel obtained by reflecting at the endpoints and periodizing with period $2$.
--
--   Let $H:\mathbb R\times\mathbb R\to\mathbb R$ be a source depending on time and space. Two integrands are defined for reals $r,s$ and a spatial point $x$. The value integrand of the Duhamel term is
--   $$
--   V(r,s,x)=\bigl(S(r-s)\,H(s,\cdot)\bigr)(x),
--   $$
--   and the second derivative integrand is
--   $$
--   W(r,s,x)=\frac{\partial^2}{\partial x^2}\bigl(S(r-s)\,H(s,\cdot)\bigr)(x),
--   $$
--   that is, the ordinary second derivative with respect to the spatial variable of the function $z\mapsto(S(r-s)H(s,\cdot))(z)$ at the point $x$.
--
--   No auxiliary facts are stated in this bundle, and no property of $H$ is assumed.
--
--   The two integrands are the integrands of the Duhamel term $\int_0^rV(r,s,x)\,ds$ and of the corresponding term $\int_0^rW(r,s,x)\,ds$ for its second spatial derivative.
-- source:
--   Chemotaxis/Paper2/IntervalFullDuhamelTimeDerivativeHolder.lean, lines 28-35, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_7a.hex_e2.Def_Chemotaxis_PDE_Interval_IntervalNeumannFullKernel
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
open MeasureTheory Filter Set Topology
open scoped Topology
noncomputable section
namespace Chemotaxis.Paper2
open Chemotaxis.IntervalDomain (intervalMeasure)
open Chemotaxis.IntervalNeumannFullKernel (intervalFullSemigroupOperator)
 def fullDuhamelValueIntegrand
    (H : ℝ → ℝ → ℝ) (r s x : ℝ) : ℝ :=
  intervalFullSemigroupOperator (r - s) (H s) x
 def fullDuhamelHessIntegrand
    (H : ℝ → ℝ → ℝ) (r s x : ℝ) : ℝ :=
  deriv (fun y : ℝ => deriv
    (fun z : ℝ => intervalFullSemigroupOperator (r - s) (H s) z) y) x
end Chemotaxis.Paper2
end
end


