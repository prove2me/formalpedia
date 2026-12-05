-- Prove2me | Definitions.hex_73.hex_10.Def_Kyprianou_Ch08_GOUCompletion_v4
-- name    : Kyprianou_Ch08_GOUCompletion_v4
-- status  : Definition
-- author  : @WillR
-- created : 2026-12-05T12:06:40.038223+00:00
-- url     : https://prove2.me/theorems/73102d18-4b1c-58fb-8edd-5dee49591a1e
-- title:
--   Generalised Ornstein–Uhlenbeck construction on the completion of the driving law
-- statement:
--   The probability space carrying the original Lévy driver may be incomplete. Complete it without changing its sample paths, characteristic triplet, Gaussian coefficient or any path-observable probability. Assert existence of the same OU process and its positive- and zero-discount exit transform there.
-- source:
--   Kyprianou (2006), Theorem 8.12.

import Definitions.hex_83.hex_9c.Def_Kyprianou_Ch08_StageCFoundation_A

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal
set_option autoImplicit false

namespace Kyprianou.Ch08.StageB

/-- Completion is a change of measurable-space presentation, not a change of
sample paths, jump measure or characteristic triplet. -/
def sourceGOUCompletedDriverObligation : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (D : SpectrallyNegativeModel Ω P),
    letI : IsProbabilityMeasure P.completion := ⟨by change P (Set.univ : Set Ω) = 1; exact measure_univ⟩
    ∃ Dc : SpectrallyNegativeModel (NullMeasurableSpace Ω P) P.completion,
      Dc.X = D.X ∧ Dc.triplet = D.triplet ∧
      Dc.gaussianCoefficient = D.gaussianCoefficient

/-- Canonical construction lives on a complete probability space. -/
def sourceGOUConstructionOnCompleteObligation : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] [P.IsComplete]
    (D : SpectrallyNegativeModel Ω P) (reversion : ℝ),
    0 < reversion → HasGOUConstruction P D reversion

/-- The actual OU transform when a lawful construction is supplied, including
the origin in the discount parameter. -/
def sourceGOUConditionalTransformObligation : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (M : GOUInput Ω P) (a y : ℝ),
    0 < a → y ≤ a →
    GOUHasLogJumpIntegrability M.driver.triplet.levyMeasure →
    (¬ HasBoundedVariationTriplet M.driver.gaussianCoefficient M.driver.triplet.levyMeasure ∨
      (HasBoundedVariationTriplet M.driver.gaussianCoefficient M.driver.triplet.levyMeasure ∧
        M.meanReversion * a < bvDrift (-M.driver.triplet.drift) M.driver.triplet.levyMeasure)) →
    IsGOUTheorem812TransformConclusion M
      (tripletLaplace (-M.driver.triplet.drift) M.driver.gaussianCoefficient M.driver.triplet.levyMeasure) y a

/-- The source may be carried on an incomplete space. Pass to its measure
completion without changing the driving path or triplet, then construct and
identify the same OU exit law. -/
def sourceCertificate_result8_12_v4 : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (D : SpectrallyNegativeModel Ω P) (reversion a y : ℝ),
    0 < reversion → 0 < a → y ≤ a →
    GOUHasLogJumpIntegrability D.triplet.levyMeasure →
    (¬ HasBoundedVariationTriplet D.gaussianCoefficient D.triplet.levyMeasure ∨
      (HasBoundedVariationTriplet D.gaussianCoefficient D.triplet.levyMeasure ∧
        reversion * a < bvDrift (-D.triplet.drift) D.triplet.levyMeasure)) →
    letI : IsProbabilityMeasure P.completion := ⟨by change P (Set.univ : Set Ω) = 1; exact measure_univ⟩
    ∃ Dc : SpectrallyNegativeModel (NullMeasurableSpace Ω P) P.completion,
      Dc.X = D.X ∧ Dc.triplet = D.triplet ∧ Dc.gaussianCoefficient = D.gaussianCoefficient ∧
      HasGOUConstruction P.completion Dc reversion ∧
      ∀ M : GOUInput (NullMeasurableSpace Ω P) P.completion,
        M.driver = Dc → M.meanReversion = reversion →
        IsGOUTheorem812TransformConclusion M
          (tripletLaplace (-D.triplet.drift) D.gaussianCoefficient D.triplet.levyMeasure) y a
end Kyprianou.Ch08.StageB


