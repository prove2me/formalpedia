-- Prove2me | Definitions.hex_83.hex_fa.Def_Kyprianou_Ch08_Exercise87And89AndGOUDrift_v3
-- name    : Kyprianou_Ch08_Exercise87And89AndGOUDrift_v3
-- status  : Definition
-- author  : @WillR
-- created : 2026-12-05T11:25:02.637164+00:00
-- url     : https://prove2.me/theorems/83faf564-234e-5acf-a61a-aa81acac32a9
-- title:
--   Canonical drift sign in the Chapter 8 hitting, ruin and GOU formulas
-- statement:
--   The canonical Lévy triplet drift is converted to the textbook sign before calling the physical-drift or triplet-Laplace helpers. This updates the boundary hitting probability, component ruin formulas and GOU hypotheses and transform.
-- source:
--   Kyprianou (2006), Theorem 8.12 and Exercises 8.7(iv) and 8.9(ii–iii).

import Definitions.hex_66.hex_c0.Def_Kyprianou_Ch08_StageCFoundation_D
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal
namespace Kyprianou.Ch08.StageB

def exercise8_7_iv_v3 : Prop :=
  ∀ (Ω : Type) [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (D : SpectrallyNegativeModel Ω P) (ψ : ℝ → ℝ)
    (W : ℝ → ℝ → ℝ),
    IsLaplaceExponent (SpectrallyNegativeModel.toData P D) ψ →
    HasSourceScaleFamily ψ W →
    ∀ p : ℝ, 0 ≤ p →
      HasFiniteRightSlopeAt ψ (Phi ψ p) ∧
      (∀ x : ℝ, 0 < x →
        (∫ ω, discountedAt p (hitNegative D.X x ω) ∂P) =
          Real.exp (Phi ψ p * x) -
            selectedRightSlope ψ (Phi ψ p) * W p x) ∧
      (HasBoundedVariationTriplet
        D.gaussianCoefficient D.triplet.levyMeasure →
        (∫ ω, discountedAt p (hitNegative D.X 0 ω) ∂P) =
          1 - selectedRightSlope ψ (Phi ψ p) /
            bvDrift (-D.triplet.drift) D.triplet.levyMeasure) ∧
      (¬ HasBoundedVariationTriplet
        D.gaussianCoefficient D.triplet.levyMeasure →
        (∫ ω, discountedAt p (hitNegative D.X 0 ω) ∂P) = 1)

def exercise8_9_ii_v3 : Prop :=
  ∀ (Ω : Type) [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (D : SpectrallyNegativeModel Ω P) (n : ℕ)
    (C : CompetingRiskPathData Ω n)
    (triples : Fin n → ProbabilityTheory.LevyKhintchineTriple),
    HasIndependentCompetingLevyComponents P n C D triples →
    (∀ i : Fin n, HasBoundedVariationTriplet
      ((triples i).gaussianVariance : ℝ)
      (triples i).levyMeasure) →
    DriftsToPositiveInfinity P D.X →
    let d := bvDrift (-D.triplet.drift) D.triplet.levyMeasure
    0 < d ∧
    ∀ (i : Fin n) (A : Set (ℝ × ℝ)),
      MeasurableSet A →
      P {ω | ComponentClaimPrePost n C i 0 A ω} =
        ∫⁻ y in Set.Ici (0 : ℝ),
          ENNReal.ofReal ((d)⁻¹) *
            (triples i).levyMeasure
              {jump | (y, y + jump) ∈ A ∧ y + jump < 0}
            ∂volume

def exercise8_9_iii_v3 : Prop :=
  ∀ (Ω : Type) [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (D : SpectrallyNegativeModel Ω P) (n : ℕ)
    (C : CompetingRiskPathData Ω n)
    (triples : Fin n → ProbabilityTheory.LevyKhintchineTriple),
    HasIndependentCompetingLevyComponents P n C D triples →
    (∀ i : Fin n, HasBoundedVariationTriplet
      ((triples i).gaussianVariance : ℝ)
      (triples i).levyMeasure ∧
      Integrable (C.component i 1) P) →
    DriftsToPositiveInfinity P D.X →
    let d := bvDrift (-D.triplet.drift) D.triplet.levyMeasure
    0 < d ∧
    ∀ i : Fin n,
      (P {ω | RuinedByComponent n C i 0 ω}).toReal =
        (bvDrift (-(triples i).drift) (triples i).levyMeasure -
          ∫ ω, C.component i 1 ω ∂P) / d

def sourceCertificate_result8_12_v3 : Prop :=
  ∀ (Ω : Type) [mΩ : MeasurableSpace Ω]
      (P : Measure Ω) [IsProbabilityMeasure P]
      (D : SpectrallyNegativeModel Ω P)
      (reversion a y : ℝ),
      0 < reversion → 0 < a → y ≤ a →
      GOUHasLogJumpIntegrability D.triplet.levyMeasure →
      (¬ HasBoundedVariationTriplet D.gaussianCoefficient D.triplet.levyMeasure ∨
        (HasBoundedVariationTriplet D.gaussianCoefficient
           D.triplet.levyMeasure ∧
         reversion * a < bvDrift (-D.triplet.drift) D.triplet.levyMeasure)) →
      HasGOUConstruction P D reversion ∧
      ∀ M : GOUInput Ω P,
        M.driver = D → M.meanReversion = reversion →
        IsGOUTheorem812TransformConclusion M
          (tripletLaplace (-D.triplet.drift)
            D.gaussianCoefficient D.triplet.levyMeasure) y a

def sourceCertificate_exercise8_7_v3 : Prop :=
  exercise8_7_i ∧ exercise8_7_ii ∧ exercise8_7_iii ∧ exercise8_7_iv_v3

def sourceCertificate_exercise8_9_v3 : Prop :=
  exercise8_9_i ∧ exercise8_9_ii_v3 ∧ exercise8_9_iii_v3

end Kyprianou.Ch08.StageB


