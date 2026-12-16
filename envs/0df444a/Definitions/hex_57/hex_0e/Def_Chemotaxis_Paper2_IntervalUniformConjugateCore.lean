-- Prove2me | Definitions.hex_57.hex_0e.Def_Chemotaxis_Paper2_IntervalUniformConjugateCore
-- name    : Chemotaxis_Paper2_IntervalUniformConjugateCore
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-16T00:05:26.760012+00:00
-- url     : https://prove2.me/theorems/570e90d7-9586-59cc-9685-9d68a5565844
-- title:
--   Uniform sup norm and contraction budgets for the conjugated mild map
-- statement:
--   For fixed equation parameters $p$ and a prescribed initial sup norm bound $M_0$, the datum-dependent collection records scalar estimates for the conjugated mild map on the interval $[0,1]$. Its sup norm ball has radius
--   $$
--   R=2M_0.
--   $$
--   The estimates record the Neumann heat contribution to the ball bound, the combined Duhamel bounds for mapping the ball into itself, and the contraction bound. The bound $M_0$ is fixed before quantifying over initial profiles. The time choice depends only on $p$ and $M_0$ and does not require a positive lower bound on the profile.
--
--   The collection specifies the quantitative part of the mild construction that is uniform over initial profiles with the prescribed sup norm bound.
-- source:
--   Chemotaxis/Paper2/IntervalUniformConjugateCore.lean, lines 30-108, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_48.hex_fa.Def_Chemotaxis_Paper2_IntervalBFormTruncatedSources
import Definitions.hex_b7.hex_c0.Def_Chemotaxis_Paper2_IntervalConjugatePicard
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
open Chemotaxis.Paper2
open MeasureTheory Set
open scoped Topology
noncomputable section
namespace Chemotaxis.IntervalConjugatePicard
open Chemotaxis.IntervalDomain
open Chemotaxis.IntervalNeumannFullKernel (intervalFullSemigroupOperator intervalFullSemigroupOperator_Linfty_bound)
open Chemotaxis.IntervalConjugateDuhamelMap (intervalConjugateDuhamelMap intervalConjugateKernelOperator)
open Chemotaxis.IntervalGradientDuhamelMap (chemFluxLifted logisticLifted)
open Chemotaxis.HeatKernelGradientEstimates (heatGradientLinftyLinftyConstant heatGradientLinftyLinftyConstant_nonneg)
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
/-- Uniform, floor-free conjugate Picard budget on the sup-norm ball.

`M0` is the datum bound supplied outside the datum quantifier, and `R = 2*M0`
is the Picard ball radius.  The fields record the part of the conjugate core
whose time choice is purely a function of `(p,M0)`: base heat-ball control,
the maps-to budget assembled from Duhamel leg bounds, and the contraction
budget. -/
structure UniformConjugateMildExistenceCore (p : CM2Params)
    (u₀ : intervalDomainPoint → ℝ) where
  T : ℝ
  M0 : ℝ
  R : ℝ
  K : ℝ
  C₀ : ℝ
  CQ : ℝ
  CL : ℝ
  CQsup : ℝ
  CLsup : ℝ
  hT : 0 < T
  hM0 : 0 < M0
  hR : 0 < R
  hK : K < 1
  hK_nn : 0 ≤ K
  hC₀ : 0 ≤ C₀
  hCQ : 0 ≤ CQ
  hCL : 0 ≤ CL
  hCQsup : 0 ≤ CQsup
  hCLsup : 0 ≤ CLsup
  hCQsup_eq :
    CQsup = R *
      (Real.sqrt (∑' k : ℕ,
        (Chemotaxis.PDE.intervalNeumannResolverGradWeight p k) ^ 2) *
          (2 * (p.ν * R ^ p.γ)))
  hCLsup_eq : CLsup = R * (p.a + p.b * R ^ p.α)
  hCQ_eq : CQ =
    Real.sqrt (∑' k : ℕ,
        (Chemotaxis.PDE.intervalNeumannResolverGradWeight p k) ^ 2) *
          (2 * (p.ν * R ^ p.γ)) +
      R * (Real.sqrt (∑' k : ℕ,
        (Chemotaxis.PDE.intervalNeumannResolverGradWeight p k) ^ 2) *
          (2 * (p.ν * (p.γ * R ^ (p.γ - 1))))) +
      R * (Real.sqrt (∑' k : ℕ,
        (Chemotaxis.PDE.intervalNeumannResolverGradWeight p k) ^ 2) *
          (2 * (p.ν * R ^ p.γ))) * p.β *
        (Real.sqrt (∑' k : ℕ,
          (Chemotaxis.PDE.intervalNeumannResolverWeight p k) ^ 2) *
            (2 * (p.ν * (p.γ * R ^ (p.γ - 1)))))
  hCL_lip : ∀ r r' : ℝ, |r| ≤ R → |r'| ≤ R →
    |Chemotaxis.Paper2.BFormPositiveDatumNegPart.truncatedLogisticLocal p r -
      Chemotaxis.Paper2.BFormPositiveDatumNegPart.truncatedLogisticLocal p r'|
        ≤ CL * |r - r'|
  hR_eq : R = 2 * M0
  hC₀_eq : C₀ = 2 * R
  hK_eq :
    K =
      |p.χ₀| * (heatGradientLinftyLinftyConstant * (2 * Real.sqrt T) * CQ)
        + T * CL
  hbase_ball : ∀ x, |u₀ x| ≤ M0
  hbase_cont : Continuous u₀
  hbase_picard_ball : ∀ t, 0 < t → t ≤ T → ∀ x : intervalDomainPoint,
    |conjugatePicardIter p u₀ 0 t x| ≤ R
  hmapsTo_budget :
    M0 + (|p.χ₀| *
      (heatGradientLinftyLinftyConstant * (2 * Real.sqrt T) * CQsup)
        + T * CLsup) ≤ R
  hmapsTo : ∀ (w : ℝ → intervalDomainPoint → ℝ),
    ∀ t, 0 < t → t ≤ T → ∀ x : intervalDomainPoint,
      |∫ s in (0 : ℝ)..t,
          intervalConjugateKernelOperator (t - s) (chemFluxLifted p (w s)) x.1|
        ≤ heatGradientLinftyLinftyConstant * (2 * Real.sqrt T) * CQsup →
      |∫ s in (0 : ℝ)..t,
          intervalFullSemigroupOperator (t - s) (logisticLifted p (w s)) x.1|
        ≤ T * CLsup →
      |intervalConjugateDuhamelMap p u₀ w t x| ≤ R
  hcontr : |p.χ₀| *
      (heatGradientLinftyLinftyConstant * (2 * Real.sqrt T) * CQ)
        + T * CL < 1
  hcont_preserved : Continuous u₀
  hmeas_preserved : Measurable (intervalDomainLift u₀)
end Chemotaxis.IntervalConjugatePicard
end
end


