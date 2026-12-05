-- Prove2me | Definitions.hex_b6.hex_d9.Def_Kyprianou_Ch08_Exercise83And810Drift_v3
-- name    : Kyprianou_Ch08_Exercise83And810Drift_v3
-- status  : Definition
-- author  : @WillR
-- created : 2026-12-05T11:22:11.05914+00:00
-- url     : https://prove2.me/theorems/b6d93ce7-12c0-527f-8ca5-944fdcffb492
-- title:
--   Chapter 8 physical-drift corrections for Exercises 8.3 and 8.10
-- statement:
--   These predicates use the same physical bounded-variation drift convention as Lemma 8.6. They correct the three renewal formulas in Exercise 8.3 and the bounded-variation atom of the last exit time in Exercise 8.10(ii). Other subparts are unchanged.
-- source:
--   A. E. Kyprianou, Introductory Lectures on Fluctuations of Lévy Processes with Applications (2006), Chapter 8, Exercises 8.3 and 8.10.

import Definitions.hex_66.hex_c0.Def_Kyprianou_Ch08_StageCFoundation_D
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal
namespace Kyprianou.Ch08.StageB

def exercise8_3_i_v3 : Prop :=
  ∀ (Ω : Type) [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (D : SpectrallyNegativeModel Ω P),
    HasBoundedVariationTriplet
      D.gaussianCoefficient D.triplet.levyMeasure →
    DriftsToPositiveInfinity P D.X →
    let d := bvDrift (-D.triplet.drift) D.triplet.levyMeasure
    0 < d ∧ (d)⁻¹ *
      (∫ y in Set.Ioi (0 : ℝ),
        descendingJumpTail D.triplet.levyMeasure y ∂volume) < 1

def exercise8_3_ii_v3 : Prop :=
  ∀ (Ω : Type) [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (D : SpectrallyNegativeModel Ω P) (ψ : ℝ → ℝ)
    (W : ℝ → ℝ → ℝ),
    IsLaplaceExponent (SpectrallyNegativeModel.toData P D) ψ →
    HasBoundedVariationTriplet
      D.gaussianCoefficient D.triplet.levyMeasure →
    DriftsToPositiveInfinity P D.X →
    HasSourceScaleFamily ψ W →
    let d := bvDrift (-D.triplet.drift) D.triplet.levyMeasure
    let ν := descendingRenewalMeasure D.triplet.levyMeasure d
    ∃ m : Measure ℝ,
      IsScaleMeasure (W 0) m ∧
      (∀ β : ℝ, 0 < β →
        (∫ x in Set.Ici (0 : ℝ),
          Real.exp (-β * x) ∂m) =
          (d - ∫ y in Set.Ioi (0 : ℝ),
            Real.exp (-β * y) *
              descendingJumpTail D.triplet.levyMeasure y ∂volume)⁻¹) ∧
      (∀ A : Set ℝ, MeasurableSet A →
        m A =
          (ENNReal.ofReal ((d)⁻¹)) *
          ∑' n : ℕ, (measureConvolvePow ν n) A)

def exercise8_3_iii_v3 : Prop :=
  ∀ (Ω : Type) [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (D : SpectrallyNegativeModel Ω P) (ψ : ℝ → ℝ)
    (W : ℝ → ℝ → ℝ),
    IsLaplaceExponent (SpectrallyNegativeModel.toData P D) ψ →
    HasSourceScaleFamily ψ W →
    HasBoundedVariationTriplet
      D.gaussianCoefficient D.triplet.levyMeasure →
    DriftsToPositiveInfinity P D.X →
    ∀ (rate μ : ℝ), 0 < rate → 0 < μ →
      (∀ y : ℝ, 0 < y →
        descendingJumpTail D.triplet.levyMeasure y =
          rate * Real.exp (-μ * y)) →
      let d := bvDrift (-D.triplet.drift) D.triplet.levyMeasure
      0 < d * μ - rate ∧
      ∀ x : ℝ, 0 ≤ x →
        W 0 x = (d)⁻¹ *
          (1 + rate / (d * μ - rate) *
            (1 - Real.exp (-(μ - rate / d) * x)))

def exercise8_10_ii_v3 : Prop :=
  ∀ (Ω : Type) [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (D : SpectrallyNegativeModel Ω P) (ψ : ℝ → ℝ)
    (W : ℝ → ℝ → ℝ),
    IsLaplaceExponent (SpectrallyNegativeModel.toData P D) ψ →
    HasSourceScaleFamily ψ W →
    (∀ᵐ ω ∂P, Filter.Tendsto (fun t : ℝ≥0 => D.X t ω)
      Filter.atTop Filter.atTop) →
    ∃ d : ℝ,
      HasPositiveFiniteRightPsiSlope ψ d ∧
      (∀ (q y : ℝ), 0 < q → y ≤ 0 →
        (∫ ω, discountedAt q (lastExitShifted D.X y ω) ∂P) =
          d * deriv (Phi ψ) q * Real.exp (Phi ψ q * y)) ∧
      (HasBoundedVariationTriplet
        D.gaussianCoefficient D.triplet.levyMeasure →
        (P {ω | lastExitShifted D.X 0 ω = 0}).toReal =
          d / bvDrift (-D.triplet.drift) D.triplet.levyMeasure) ∧
      (¬ HasBoundedVariationTriplet
        D.gaussianCoefficient D.triplet.levyMeasure →
        (P {ω | lastExitShifted D.X 0 ω = 0}).toReal = 0)

def sourceCertificate_exercise8_3_v3 : Prop :=
  exercise8_3_i_v3 ∧ exercise8_3_ii_v3 ∧ exercise8_3_iii_v3

def sourceCertificate_exercise8_10_v3 : Prop :=
  exercise8_10_i ∧ exercise8_10_ii_v3 ∧ exercise8_10_iii ∧ exercise8_10_iv

end Kyprianou.Ch08.StageB


