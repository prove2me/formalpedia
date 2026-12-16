-- Prove2me | Definitions.hex_d8.hex_35.Def_Chemotaxis_Paper2_IntervalBFormCoefficientWeakTest
-- name    : Chemotaxis_Paper2_IntervalBFormCoefficientWeakTest
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-16T00:05:26.579617+00:00
-- url     : https://prove2.me/theorems/d835dce7-26a1-5d5d-8dbe-908b14ad9dc2
-- title:
--   Neumann cosine coefficient formulation of the negative-part test
-- statement:
--   Let $\lambda_k=(k\pi)^2$ be the Neumann cosine eigenvalues on $[0,1]$. The auxiliary summation identity applies to real sequences satisfying $\dot a_k=-\lambda_k a_k+q_k$ for every $k\ge 0$. If both $(\lambda_k a_k\widehat\phi_k)_k$ and $(q_k\widehat\phi_k)_k$ are summable, then
--   $$
--   \sum_{k\ge 0}\dot a_k\widehat\phi_k+\sum_{k\ge 0}\lambda_k a_k\widehat\phi_k=\sum_{k\ge 0}q_k\widehat\phi_k.
--   $$
--   The bundle introduces coefficient data at a fixed time $t$ for the test $\phi=-u_-(t,\cdot)$. The data comprise the solution, time derivative, and source coefficients, their coefficient evolution equations, and the identifications of the tested time derivative, diffusion, and source pairings. The time pairing includes interchange with summation, and the diffusion pairing uses integration by parts for the full cosine series. The bundle also specializes these data to the Picard limit of the truncated mild equation at its prescribed existence time.
--
--   These data are sufficient for the weak identity at the chosen time with the single test $-u_-(t,\cdot)$, both for a general trajectory with the stated data and for the truncated Picard limit with the specialized data.
-- source:
--   Chemotaxis/Paper2/IntervalBFormCoefficientWeakTest.lean, lines 25-164, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_b3.hex_d6.Def_Chemotaxis_Paper2_IntervalBFormMildToWeakSpectral
import Definitions.hex_ef.hex_37.Def_Chemotaxis_Paper2_IntervalBFormNegativePartEnergy
import Definitions.hex_03.hex_94.Def_Chemotaxis_Paper2_IntervalBFormTruncatedPicard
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
open scoped BigOperators Topology
open Chemotaxis.IntervalDomain (intervalDomain intervalDomainLift intervalDomainPoint intervalMeasure)
open Chemotaxis.CosineSpectrum (cosineMode)
noncomputable section
namespace Chemotaxis.Paper2.BFormPositiveDatumNegPart
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
/-- Summed tested ODE:
from `a'_k = -λ_k a_k + src_k`, after testing by `φ̂_k` and summing, the
Laplacian sum moves to the left. -/
theorem coefficient_tested_ode_tsum
    {a adot src φhat : ℕ → ℝ}
    (hode : ∀ k, adot k = -unitIntervalCosineEigenvalue k * a k + src k)
    (hlap : Summable (fun k => unitIntervalCosineEigenvalue k * a k * φhat k))
    (hsrc : Summable (fun k => src k * φhat k)) :
    (∑' k : ℕ, adot k * φhat k)
      + (∑' k : ℕ, unitIntervalCosineEigenvalue k * a k * φhat k)
        =
      ∑' k : ℕ, src k * φhat k := by
  classical
  have hsum :
      (∑' k : ℕ, adot k * φhat k)
        =
      -(∑' k : ℕ, unitIntervalCosineEigenvalue k * a k * φhat k)
        + (∑' k : ℕ, src k * φhat k) := by
    calc
      (∑' k : ℕ, adot k * φhat k)
          =
        ∑' k : ℕ,
          (-(unitIntervalCosineEigenvalue k * a k * φhat k)
            + src k * φhat k) := by
            exact tsum_congr (fun k => by
              rw [hode k]
              ring)
      _ =
          (∑' k : ℕ,
            -(unitIntervalCosineEigenvalue k * a k * φhat k))
            + (∑' k : ℕ, src k * φhat k) := by
            exact Summable.tsum_add hlap.neg hsrc
      _ =
          -(∑' k : ℕ, unitIntervalCosineEigenvalue k * a k * φhat k)
            + (∑' k : ℕ, src k * φhat k) := by
            rw [tsum_neg]
  rw [hsum]
  ring
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
/-- Coefficient-route data for the single test `φ = -u_-(t)`.  The analytic
work is isolated in the three tested-pairing fields: time Leibniz/tsum
interchange, full-series gradient IBP, and source-pairing identification. -/
structure NegativePartCoefficientWeakTestData
    (p : CM2Params) (u : ℝ → intervalDomainPoint → ℝ) (t : ℝ) where
  coeff : ℕ → ℝ
  coeffTimeDeriv : ℕ → ℝ
  sourceCoeff : ℕ → ℝ
  coeff_ode :
    ∀ k, coeffTimeDeriv k =
      -unitIntervalCosineEigenvalue k * coeff k + sourceCoeff k
  lap_summable :
    Summable (fun k : ℕ =>
      unitIntervalCosineEigenvalue k * coeff k *
        cosineTestCoeff (negativePartTest u t) k)
  source_summable :
    Summable (fun k : ℕ =>
      sourceCoeff k * cosineTestCoeff (negativePartTest u t) k)
  time_leibniz_tsum :
    (∫ x,
        intervalDomainLift
            (fun z : intervalDomainPoint =>
              intervalDomain.timeDeriv u t z) x * negativePartTest u t x
        ∂ intervalMeasure 1)
      =
    ∑' k : ℕ, coeffTimeDeriv k *
      cosineTestCoeff (negativePartTest u t) k
  gradient_ibp_tsum :
    (∫ x,
        deriv (intervalDomainLift (u t)) x * deriv (negativePartTest u t) x
        ∂ intervalMeasure 1)
      =
    ∑' k : ℕ, unitIntervalCosineEigenvalue k * coeff k *
      cosineTestCoeff (negativePartTest u t) k
  source_pairing :
    (∑' k : ℕ, sourceCoeff k * cosineTestCoeff (negativePartTest u t) k)
      =
    p.χ₀ *
      (∫ x,
        truncatedChemFluxLifted p (u t) x
          * deriv (negativePartTest u t) x
        ∂ intervalMeasure 1)
      + (∫ x, truncatedLogisticLifted p (u t) x * negativePartTest u t x
        ∂ intervalMeasure 1)
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
/-- The coefficient route gives the negative-part weak identity, without using
the mild-to-classical bridge. -/
theorem negativePartWeakTestIdentityAt_of_coefficientData
    {p : CM2Params} {u : ℝ → intervalDomainPoint → ℝ} {t : ℝ}
    (H : NegativePartCoefficientWeakTestData p u t) :
    NegativePartWeakTestIdentityAt p u t := by
  classical
  let φhat : ℕ → ℝ := fun k => cosineTestCoeff (negativePartTest u t) k
  have htested :=
    coefficient_tested_ode_tsum
      (a := H.coeff) (adot := H.coeffTimeDeriv)
      (src := H.sourceCoeff) (φhat := φhat)
      H.coeff_ode H.lap_summable H.source_summable
  unfold NegativePartWeakTestIdentityAt
  calc
    (∫ x,
        intervalDomainLift
            (fun z : intervalDomainPoint =>
              intervalDomain.timeDeriv u t z) x * negativePartTest u t x
        ∂ intervalMeasure 1)
      + (∫ x,
          deriv (intervalDomainLift (u t)) x * deriv (negativePartTest u t) x
          ∂ intervalMeasure 1)
        =
      (∑' k : ℕ, H.coeffTimeDeriv k * φhat k)
        + (∑' k : ℕ,
            unitIntervalCosineEigenvalue k * H.coeff k * φhat k) := by
          rw [H.time_leibniz_tsum, H.gradient_ibp_tsum]
    _ = ∑' k : ℕ, H.sourceCoeff k * φhat k := htested
    _ =
      p.χ₀ *
        (∫ x,
          truncatedChemFluxLifted p (u t) x
            * deriv (negativePartTest u t) x
          ∂ intervalMeasure 1)
        + (∫ x, truncatedLogisticLifted p (u t) x * negativePartTest u t x
          ∂ intervalMeasure 1) := H.source_pairing
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
/-- Coefficient-route data specialized to the faithful truncated Picard limit. -/
abbrev TruncatedNegativePartCoefficientWeakTestData
    (p : CM2Params) {u₀ : intervalDomainPoint → ℝ}
    (DT : TruncatedConjugateMildExistenceData p u₀) (t : ℝ) : Type :=
  NegativePartCoefficientWeakTestData p
    (truncatedConjugatePicardLimit p u₀ DT.T) t
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
/-- ATOM A1: coefficient-route weak identity for the negative-part test at the
truncated Picard limit. -/
theorem truncatedNegativePartWeakTestIdentityAt_of_coefficientData
    {p : CM2Params} {u₀ : intervalDomainPoint → ℝ}
    {DT : TruncatedConjugateMildExistenceData p u₀} {t : ℝ}
    (H : TruncatedNegativePartCoefficientWeakTestData p DT t) :
    NegativePartWeakTestIdentityAt p
      (truncatedConjugatePicardLimit p u₀ DT.T) t :=
  negativePartWeakTestIdentityAt_of_coefficientData H
end Chemotaxis.Paper2.BFormPositiveDatumNegPart
end
end


