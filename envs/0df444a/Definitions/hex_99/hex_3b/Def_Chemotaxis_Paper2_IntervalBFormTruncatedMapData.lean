-- Prove2me | Definitions.hex_99.hex_3b.Def_Chemotaxis_Paper2_IntervalBFormTruncatedMapData
-- name    : Chemotaxis_Paper2_IntervalBFormTruncatedMapData
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-16T00:11:15.370993+00:00
-- url     : https://prove2.me/theorems/993b959c-eb02-5a80-930d-ebf7a41163bd
-- title:
--   Negative-part energy data for the truncated mild solution
-- statement:
--   The weak testing data require, for every $0<t\le T$, a cosine-coefficient formulation of the negative-part test for the truncated mild limit itself. They supply the weak negative-part testing identity at each such time. The regular energy data add a nonnegative constant $\ell$, an energy derivative function $E'$, and an energy estimate whose full statement is not included in the excerpt. Under these data the auxiliary theorem gives
--   $$
--   u(t,x)\ge0\qquad\text{for every }0<t\le T\text{ and every }x\in[0,1].
--   $$
--
--   This bundle provides the weak testing and energy hypotheses for nonnegativity of the truncated solution directly, without first identifying it with a solution of the untruncated equation.
-- source:
--   Chemotaxis/Paper2/IntervalBFormTruncatedMapData.lean, lines 17-128, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_d8.hex_35.Def_Chemotaxis_Paper2_IntervalBFormCoefficientWeakTest
import Definitions.hex_16.hex_a8.Def_Chemotaxis_Paper2_IntervalBFormRegularNegativePartEnergy
import Definitions.hex_4c.hex_a1.Def_Chemotaxis_Paper2_IntervalDomainL2UniquenessCertificate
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
open Chemotaxis.Paper2
open Filter Topology Set MeasureTheory
open scoped Topology
open Chemotaxis.IntervalDomain (intervalDomainPoint intervalMeasure)
noncomputable section
namespace Chemotaxis.Paper2.BFormPositiveDatumNegPart
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
/-- Regular mild-to-weak data for the negative-part test, stated directly by
the coefficient weak-test route for the faithful truncated Picard fixed point. -/
structure TruncatedNegativePartMildToWeakRegularData
    (p : CM2Params) {u₀ : intervalDomainPoint → ℝ}
    (DT : TruncatedConjugateMildExistenceData p u₀) where
  coeff_weak :
    ∀ t, 0 < t → t ≤ DT.T →
      TruncatedNegativePartCoefficientWeakTestData p DT t
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
theorem TruncatedNegativePartMildToWeakRegularData.weakTest
    {p : CM2Params} {u₀ : intervalDomainPoint → ℝ}
    {DT : TruncatedConjugateMildExistenceData p u₀}
    (H : TruncatedNegativePartMildToWeakRegularData p DT) :
    ∀ t, 0 < t → t ≤ DT.T →
      NegativePartWeakTestIdentityAt p
        (truncatedConjugatePicardLimit p u₀ DT.T) t := by
  intro t ht htT
  exact truncatedNegativePartWeakTestIdentityAt_of_coefficientData
    (H.coeff_weak t ht htT)
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
/-- Regular negative-part energy core for the faithful truncated Picard fixed
point itself, with no bridge through the full Picard limit. -/
structure TruncatedNegativePartEnergyCoreRegularData
    (p : CM2Params) {u₀ : intervalDomainPoint → ℝ}
    (DT : TruncatedConjugateMildExistenceData p u₀) where
  weak_regular : TruncatedNegativePartMildToWeakRegularData p DT
  ell : ℝ
  hell_nonneg : 0 ≤ ell
  E' : ℝ → ℝ
  estimate :
    NegativePartEnergyEstimateRegularData p DT.T
      (truncatedConjugatePicardLimit p u₀ DT.T) ell E'
  energy_cont :
    ContinuousOn
      (negativePartEnergy (truncatedConjugatePicardLimit p u₀ DT.T))
      (Set.Icc (0 : ℝ) DT.T)
  energy_has_deriv :
    ∀ t ∈ Set.Ico (0 : ℝ) DT.T,
      HasDerivWithinAt
        (negativePartEnergy (truncatedConjugatePicardLimit p u₀ DT.T))
        (E' t) (Set.Ici t) t
  energy_integrable :
    ∀ t, 0 < t → t ≤ DT.T →
      Integrable
        (fun x =>
          (negativePartLift
            (truncatedConjugatePicardLimit p u₀ DT.T t) x) ^ 2)
        (intervalMeasure 1)
  initial_vanishes :
    ∀ ε > 0, ∃ δ > 0, ∀ s, 0 < s → s < δ → s < DT.T →
      negativePartEnergy
        (truncatedConjugatePicardLimit p u₀ DT.T) s < ε
  zero_energy_to_pointwise_nonneg :
    ∀ t, 0 < t → t ≤ DT.T →
      negativePartEnergy
        (truncatedConjugatePicardLimit p u₀ DT.T) t = 0 →
        ∀ x : intervalDomainPoint,
          0 ≤ truncatedConjugatePicardLimit p u₀ DT.T t x
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
theorem truncatedConjugatePicardLimit_nonneg_of_truncated_regular_energyCore
    {p : CM2Params} {u₀ : intervalDomainPoint → ℝ}
    {DT : TruncatedConjugateMildExistenceData p u₀}
    (H : TruncatedNegativePartEnergyCoreRegularData p DT) :
    ∀ t, 0 < t → t ≤ DT.T → ∀ x : intervalDomainPoint,
      0 ≤ truncatedConjugatePicardLimit p u₀ DT.T t x := by
  intro t ht htT x
  let u := truncatedConjugatePicardLimit p u₀ DT.T
  let E := negativePartEnergy u
  have hE_nonneg : ∀ τ, 0 < τ → τ ≤ DT.T → 0 ≤ E τ := by
    intro τ hτ0 hτT
    have _hint := H.energy_integrable τ hτ0 hτT
    have hnn :
        0 ≤ᵐ[intervalMeasure 1]
          fun x => (negativePartLift (u τ) x) ^ 2 :=
      Eventually.of_forall fun x => negativePartEnergyDensity_nonneg u τ x
    exact MeasureTheory.integral_nonneg_of_ae hnn
  have hderiv_le :
      ∀ τ, 0 < τ → τ < DT.T → H.E' τ ≤ (2 * H.ell) * E τ := by
    intro τ hτ0 hτT
    have hτTle : τ ≤ DT.T := le_of_lt hτT
    have hweak := H.weak_regular.weakTest τ hτ0 hτTle
    have hhalf := negativePart_half_energy_deriv_le_regular
      H.estimate hweak hτ0 hτTle
    nlinarith
  have hgron :
      ∃ K : ℝ, 0 ≤ K ∧
        ∀ s t, 0 < s → s ≤ t → t ≤ DT.T →
          E t ≤ E s * Real.exp (K * (t - s)) := by
    refine ⟨2 * H.ell, mul_nonneg (by norm_num) H.hell_nonneg, ?_⟩
    intro s τ hs hst hτT
    have hcont : ContinuousOn E (Set.Icc s τ) :=
      H.energy_cont.mono (by
        intro r hr
        exact ⟨le_trans (le_of_lt hs) hr.1, le_trans hr.2 hτT⟩)
    have hderiv :
        ∀ r ∈ Set.Ico s τ, HasDerivWithinAt E (H.E' r) (Set.Ici r) r := by
      intro r hr
      exact H.energy_has_deriv r
        ⟨le_of_lt (lt_of_lt_of_le hs hr.1), lt_of_lt_of_le hr.2 hτT⟩
    have hbound :
        ∀ r ∈ Set.Ico s τ, H.E' r ≤ (2 * H.ell) * E r := by
      intro r hr
      exact hderiv_le r (lt_of_lt_of_le hs hr.1) (lt_of_lt_of_le hr.2 hτT)
    exact Chemotaxis.Paper2.intervalDomainL2_gronwall_exp_of_diffIneq
      (E := E) (E' := H.E') (K := 2 * H.ell)
      hst hcont hderiv hbound
  have hE_zero_closed :
      ∀ τ, 0 < τ → τ ≤ DT.T → E τ = 0 :=
    energy_eq_zero_of_positive_time_gronwall hE_nonneg hgron H.initial_vanishes
  have hE_zero : E t = 0 := hE_zero_closed t ht htT
  exact H.zero_energy_to_pointwise_nonneg t ht htT hE_zero x
end Chemotaxis.Paper2.BFormPositiveDatumNegPart
end
end


