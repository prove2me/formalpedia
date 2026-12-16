-- Prove2me | Definitions.hex_59.hex_1c.Def_Chemotaxis_Paper2_IntervalDomainTheorem13CorrectedBoundedness
-- name    : Chemotaxis_Paper2_IntervalDomainTheorem13CorrectedBoundedness
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:24:36.659671+00:00
-- url     : https://prove2.me/theorems/591ccca1-0fc3-5ea7-a370-b7a02d47b4cf
-- title:
--   Corrected strong logistic condition on the interval
-- statement:
--   The condition is a disjunction of four alternatives and uses the critical coefficient $K$ defined by the interval right lower limit. The first two alternatives are
--   $$
--   \bigl(\beta\ge0\ \land\ \alpha>m+\gamma-1\bigr)
--   \qquad\text{or}\qquad
--   \bigl(\beta\ge\tfrac12\ \land\ \alpha>2m+\gamma-2\bigr).
--   $$
--   The third begins with $\beta\ge0$ and $\alpha=m+\gamma-1$. Its remaining threshold is not fully visible in the supplied excerpt. The fourth has $\beta\ge\tfrac12$ and $\alpha=2m+\gamma-2$, together with the sensitivity restriction and the additional requirement $q_*>2-2m$.
--
--   Its role is to distinguish the strict damping regimes from the critical regimes and to enforce the exponent restriction needed in the fourth alternative.
-- source:
--   Chemotaxis/Paper2/IntervalDomainTheorem13CorrectedBoundedness.lean, lines 28-46, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_ad.hex_c5.Def_Chemotaxis_Paper2_IntervalDomainTheorem13CriticalConstants
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Abs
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
import Mathlib.Analysis.InnerProductSpace.NormPow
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
import Mathlib.Topology.Algebra.Order.LiminfLimsup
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
noncomputable section
namespace Chemotaxis.Paper2.IntervalDomainTheorem13CorrectedBoundedness
open Chemotaxis.Paper2
open Chemotaxis.Paper2.IntervalDomainTheorem13CriticalConstants
/-- The four alternatives of Theorem 1.3 with the literal interval value of
`K`.  Alternative (iv) contains the additional exponent-domain condition
`q_* > 2 - 2m` required to invoke Proposition 2.2 at the threshold. -/
def CorrectedStrongLogisticCondition (p : CM2Params) : Prop :=
  (0 ≤ p.β ∧ p.m + p.γ - 1 < p.α) ∨
    ((1 / 2 : ℝ) ≤ p.β ∧ 2 * p.m + p.γ - 2 < p.α) ∨
    (0 ≤ p.β ∧ p.α = p.m + p.γ - 1 ∧
      (positivePart ((p.N : ℝ) * p.α - 2) = 0 ∨
        p.χ₀ <
          ((positivePart ((p.N : ℝ) * p.α - 2) + 2 * p.m) * p.b) /
            (positivePart ((p.N : ℝ) * p.α - 2) *
              (p.ν + Psi_beta p.β * theorem13CriticalK p)))) ∨
    ((1 / 2 : ℝ) ≤ p.β ∧ p.α = 2 * p.m + p.γ - 2 ∧
      2 - 2 * p.m < theorem13CriticalQStar p ∧
      (positivePart ((p.N : ℝ) * p.α - 2) = 0 ∨
        p.χ₀ < Real.sqrt
          (8 * p.b /
            (positivePart ((p.N : ℝ) * p.α - 2) *
              Theta_beta (2 * p.β - 1) * theorem13CriticalK p))))
end Chemotaxis.Paper2.IntervalDomainTheorem13CorrectedBoundedness
end
end


