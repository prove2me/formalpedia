-- Prove2me | Definitions.hex_9b.hex_c6.Def_Chemotaxis_Paper3_IntervalDomainEliminatedNonlinearity
-- name    : Chemotaxis_Paper3_IntervalDomainEliminatedNonlinearity
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T20:53:32.219793+00:00
-- url     : https://prove2.me/theorems/9bc66b4d-4996-5aca-9dc9-3587793f7905
-- title:
--   Eliminated chemotactic flux and its nonlinear remainder
-- statement:
--   Let $z=v-v_*$, $q=(1+v)^{-\beta}$, and $q_*=(1+v_*)^{-\beta}$. The full and linearized pointwise fluxes are $u^m qz_x$ and $u_*^m q_*z_{1,x}$. Their difference $R$ has the following exact decomposition whenever $z_x=z_{1,x}+z_{2,x}$.
--
--   $$
--   R=(u^m-u_*^m)q_*z_{1,x}+u^m q_*z_{2,x}+u^m(q-q_*)z_x.
--   $$
--
--   The decomposition separates the changes in the density factor, the signal gradient, and the sensitivity factor before the outer divergence is applied.
-- source:
--   Chemotaxis/Paper3/IntervalDomainEliminatedNonlinearity.lean, lines 17-46, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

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
import Mathlib.Analysis.Convex.Integral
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
namespace Chemotaxis.Paper3
open Real
noncomputable section
/-- Full eliminated flux at one spatial point.  The `uPow` argument is `u^m`,
`q=(1+v)^(-beta)`, and `zGrad` is the gradient of `v-vStar`. -/
def paper3EliminatedFluxValue
    (uPow q zGrad : ℝ) : ℝ :=
  uPow * q * zGrad
/-- Linearized eliminated flux at the same point. -/
def paper3EliminatedLinearFluxValue
    (uStarPow qStar z1Grad : ℝ) : ℝ :=
  uStarPow * qStar * z1Grad
/-- Nonlinear chemotaxis flux remainder before the outer divergence. -/
def paper3EliminatedFluxRemainder
    (uPow uStarPow q qStar zGrad z1Grad : ℝ) : ℝ :=
  paper3EliminatedFluxValue uPow q zGrad -
    paper3EliminatedLinearFluxValue uStarPow qStar z1Grad
/-- Exact three-term expansion of the eliminated flux remainder. -/
theorem paper3EliminatedFluxRemainder_eq
    (uPow uStarPow q qStar zGrad z1Grad z2Grad : ℝ)
    (hz : zGrad = z1Grad + z2Grad) :
    paper3EliminatedFluxRemainder
        uPow uStarPow q qStar zGrad z1Grad =
      (uPow - uStarPow) * qStar * z1Grad +
        uPow * qStar * z2Grad +
          uPow * (q - qStar) * zGrad := by
  simp only [paper3EliminatedFluxRemainder,
    paper3EliminatedFluxValue, paper3EliminatedLinearFluxValue]
  rw [hz]
  ring
end
end Chemotaxis.Paper3
end


