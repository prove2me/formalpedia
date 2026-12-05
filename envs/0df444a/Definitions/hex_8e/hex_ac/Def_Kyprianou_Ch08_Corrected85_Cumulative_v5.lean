-- Prove2me | Definitions.hex_8e.hex_ac.Def_Kyprianou_Ch08_Corrected85_Cumulative_v5
-- name    : Kyprianou_Ch08_Corrected85_Cumulative_v5
-- status  : Definition
-- author  : @WillR
-- created : 2026-12-05T11:01:11.160968+00:00
-- url     : https://prove2.me/theorems/8eacb87e-4286-58f2-9e6c-fbdc8f0bde33
-- title:
--   Chapter 8 corrected origin-slope and cumulative statements
-- statement:
--   Exercise 8.5 retains its proved asymptotic part and uses the physical bounded-variation drift for the right-slope formula. The cumulative Chapter 8 proposition replaces only this exercise; all other components are unchanged.
-- source:
--   A. E. Kyprianou, Introductory Lectures on Fluctuations of Lévy Processes with Applications (2006), Chapter 8, Exercise 8.5(ii), pp. 234–235 and solution pp. 345–346.

import Definitions.hex_90.hex_62.Def_Kyprianou_Ch08_Corrected89_Cumulative_v4

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal

namespace Kyprianou.Ch08.StageB

/-- Part (ii) uses the physical drift in the same convention as Lemma 8.6. -/
def exercise8_5_ii_v3 : Prop :=
  ∀ (Ω : Type) [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (D : SpectrallyNegativeModel Ω P)
    (ψ : ℝ → ℝ) (W : ℝ → ℝ → ℝ),
    IsLaplaceExponent (SpectrallyNegativeModel.toData P D) ψ →
    HasSourceScaleFamily ψ W →
    ∀ q : ℝ, 0 ≤ q →
      (¬ HasBoundedVariationTriplet
        D.gaussianCoefficient D.triplet.levyMeasure →
        (0 < D.gaussianCoefficient ^ 2 →
          HasExtendedRightSlope (W q)
            (((2 / D.gaussianCoefficient ^ 2 : ℝ) : EReal))) ∧
        (D.gaussianCoefficient = 0 →
          HasExtendedRightSlope (W q) (⊤ : EReal))) ∧
      (HasBoundedVariationTriplet
        D.gaussianCoefficient D.triplet.levyMeasure →
        (D.triplet.levyMeasure (Set.Iio (0 : ℝ)) < ⊤ →
          HasExtendedRightSlope (W q)
            ((((D.triplet.levyMeasure (Set.Iio (0 : ℝ))).toReal + q) /
              (bvDrift (-D.triplet.drift) D.triplet.levyMeasure) ^ 2 : ℝ))) ∧
        (D.triplet.levyMeasure (Set.Iio (0 : ℝ)) = ⊤ →
          HasExtendedRightSlope (W q) (⊤ : EReal)))

def sourceCertificate_exercise8_5_v3 : Prop := exercise8_5_i ∧ exercise8_5_ii_v3

def sourceCertificate_chapterEightMain_v5 : Prop :=
  sourceCertificate_result8_1 ∧
  sourceCertificate_result8_2 ∧
  sourceCertificate_result8_3 ∧
  sourceCertificate_result8_4 ∧
  sourceCertificate_result8_5 ∧
  sourceCertificate_result8_6_v3 ∧
  sourceCertificate_result8_7 ∧
  sourceCertificate_result8_8 ∧
  sourceCertificate_result8_9_v3 ∧
  sourceCertificate_result8_10 ∧
  sourceCertificate_result8_11 ∧
  sourceCertificate_result8_12 ∧
  sourceCertificate_exercise8_1 ∧
  sourceCertificate_exercise8_2 ∧
  sourceCertificate_exercise8_3 ∧
  sourceCertificate_exercise8_4 ∧
  sourceCertificate_exercise8_5_v3 ∧
  sourceCertificate_exercise8_6 ∧
  sourceCertificate_exercise8_7 ∧
  sourceCertificate_exercise8_8 ∧
  sourceCertificate_exercise8_9 ∧
  sourceCertificate_exercise8_10 ∧
  sourceCertificate_exercise8_11 ∧
  sourceCertificate_exercise8_12

end Kyprianou.Ch08.StageB


