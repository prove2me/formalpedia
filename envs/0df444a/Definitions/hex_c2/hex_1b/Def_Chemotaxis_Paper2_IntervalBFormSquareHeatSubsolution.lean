-- Prove2me | Definitions.hex_c2.hex_1b.Def_Chemotaxis_Paper2_IntervalBFormSquareHeatSubsolution
-- name    : Chemotaxis_Paper2_IntervalBFormSquareHeatSubsolution
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T22:00:21.60448+00:00
-- url     : https://prove2.me/theorems/c21b2076-0944-5575-b048-5a2468f6889b
-- title:
--   Squared Neumann heat barrier and residual estimate
-- statement:
--   With $S_N$ the full Neumann heat semigroup on $[0,1]$, the barrier is $w(t,x)=e^{-Mt}(S_N(t)f(x))^2$. Its seed $f$ is continuous and nonnegative on $[0,1]$, is positive at some point of $[0,1]$, and satisfies $f(x)^2\le u_0(x)$ at every point of $[0,1]$. The linear drift and reaction residual is $w_t-w_{xx}-Bw_x-Cw$. The associated algebraic expression satisfies
--   $$
--   -Mh^2-2q^2-2bhq-ch^2\le0
--   $$
--   for real $A,D,M,b,c,h,q$ whenever $|b|\le A$, $-c\le D$, and $A^2/2+D\le M$. In particular, under the drift bound the mixed and gradient terms satisfy $-2q^2-2bhq\le (A^2/2)h^2$.
--
--   The definitions specify the barrier, its initial comparison, and the residual to be estimated. The auxiliary inequality supplies the sign of that residual when $h$ is the heat evolution and $q$ is its spatial derivative.
-- source:
--   Chemotaxis/Paper2/IntervalBFormSquareHeatSubsolution.lean, lines 20-74, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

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
open Filter Topology Set
open Chemotaxis.IntervalDomain (intervalDomain intervalDomainLift intervalDomainPoint)
open Chemotaxis.IntervalNeumannFullKernel (intervalFullSemigroupOperator)
open Chemotaxis.Paper2
noncomputable section
namespace Chemotaxis.Paper2.BFormPositiveDatumNegPart
/-- The squared heat lower barrier
`w(t,x) = exp (-M t) * (S_N(t) f x)^2`. -/
def squareHeatBarrier (M : ℝ) (f : ℝ → ℝ) (t x : ℝ) : ℝ :=
  Real.exp (-M * t) * (intervalFullSemigroupOperator t f x) ^ 2
/-- Seed data for the squared heat barrier.  The final field is the initial
comparison `f^2 ≤ u₀`. -/
structure SquareHeatSeed (u₀ f : ℝ → ℝ) : Prop where
  continuousOn : ContinuousOn f (Set.Icc (0 : ℝ) 1)
  nonneg : ∀ y ∈ Set.Icc (0 : ℝ) 1, 0 ≤ f y
  pos_somewhere : ∃ y₀ ∈ Set.Icc (0 : ℝ) 1, 0 < f y₀
  square_le_initial : ∀ y ∈ Set.Icc (0 : ℝ) 1, f y ^ 2 ≤ u₀ y
/-- Residual of the linear drift-reaction operator
`∂ₜw - ∂ₓₓw - B ∂ₓw - Cw`. -/
def neumannLinearDriftResidual
    (B C w : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ :=
  deriv (fun τ : ℝ => w τ x) t
    - deriv (fun z : ℝ => deriv (fun y : ℝ => w t y) z) x
    - B t x * deriv (fun y : ℝ => w t y) x
    - C t x * w t x
/-- Algebraic core of the squared-barrier residual after using `h_t = h_xx`. -/
def squareHeatResidualCore (M b c h hx : ℝ) : ℝ :=
  -M * h ^ 2 - 2 * hx ^ 2 - 2 * b * h * hx - c * h ^ 2
/-- The completing-the-square estimate:
`-2 hx^2 - 2 b h hx ≤ (A^2 / 2) h^2`, and hence the whole residual core is
nonpositive when `M ≥ A^2/2 + D` and `-c ≤ D`. -/
theorem squareHeatResidualCore_nonpos_of_bounds
    {A D M b c h hx : ℝ}
    (hb : |b| ≤ A) (hc : -c ≤ D) (hM : A ^ 2 / 2 + D ≤ M) :
    squareHeatResidualCore M b c h hx ≤ 0 := by
  unfold squareHeatResidualCore
  have hcross :
      -2 * hx ^ 2 - 2 * b * h * hx ≤ (A ^ 2 / 2) * h ^ 2 := by
    have hcross_b :
        -2 * hx ^ 2 - 2 * b * h * hx ≤ (b ^ 2 / 2) * h ^ 2 := by
      have hsq : 0 ≤ (2 * hx + b * h) ^ 2 :=
        sq_nonneg (2 * hx + b * h)
      nlinarith
    have hA_nonneg : 0 ≤ A := le_trans (abs_nonneg b) hb
    have hb_absA : |b| ≤ |A| := by
      rwa [abs_of_nonneg hA_nonneg]
    have hbsq : b ^ 2 ≤ A ^ 2 := sq_le_sq.mpr hb_absA
    have hh : 0 ≤ h ^ 2 := sq_nonneg h
    have hscale : (b ^ 2 / 2) * h ^ 2 ≤ (A ^ 2 / 2) * h ^ 2 := by
      nlinarith
    linarith
  have hh : 0 ≤ h ^ 2 := sq_nonneg h
  nlinarith
end Chemotaxis.Paper2.BFormPositiveDatumNegPart
end
end


