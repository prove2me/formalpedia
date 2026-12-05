-- Prove2me | Definitions.hex_74.hex_95.Def_Kyprianou_Ch08_Exercise86_v3
-- name    : Kyprianou_Ch08_Exercise86_v3
-- status  : Definition
-- author  : @WillR
-- created : 2026-12-05T11:21:45.778905+00:00
-- url     : https://prove2.me/theorems/749589d9-6b79-5419-a9b5-47cc7514a92b
-- title:
--   Kyprianou Chapter 8 Exercise 8.6 corrected source predicates
-- statement:
--   The corrected Chapter 8 Exercise 8.6 source predicates, separating strict-negative-level pure-jump passage from the unchanged Gaussian formula.
-- source:
--   Kyprianou (2006), Chapter 8, Exercise 8.6.

import Definitions.hex_c8.hex_47.Def_Kyprianou_Ch08_StageCFoundation_B

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal

namespace Kyprianou.Ch08.StageB

/-- For a pure-jump spectrally negative process, there is no downward
creeping at a level strictly below its starting value. At the starting
level, strict passage can occur at time zero under downward regularity. -/
def exercise8_6_noGaussian_v3 : Prop :=
  ∀ (Ω : Type) [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (D : SpectrallyNegativeModel Ω P) (ψ : ℝ → ℝ)
    (W : ℝ → ℝ → ℝ),
    IsLaplaceExponent (SpectrallyNegativeModel.toData P D) ψ →
    HasSourceScaleFamily ψ W →
    ∀ x : ℝ, x < 0 → D.gaussianCoefficient = 0 →
      (P {ω | postPassageValue D.X
        (tauMinus D.X x ω) ω = some x}).toReal = 0

/-- The Gaussian formula is unchanged, including its right derivative at
zero for the level equal to the starting value. -/
def exercise8_6_gaussian_v3 : Prop :=
  ∀ (Ω : Type) [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (D : SpectrallyNegativeModel Ω P) (ψ : ℝ → ℝ)
    (W : ℝ → ℝ → ℝ),
    IsLaplaceExponent (SpectrallyNegativeModel.toData P D) ψ →
    HasSourceScaleFamily ψ W →
    ∀ x : ℝ, x ≤ 0 → 0 < D.gaussianCoefficient ^ 2 →
      HasDerivWithinAt (W 0)
        (derivWithin (W 0) (Set.Ici (-x)) (-x))
        (Set.Ici (-x)) (-x) ∧
      (P {ω | postPassageValue D.X
        (tauMinus D.X x ω) ω = some x}).toReal =
        D.gaussianCoefficient ^ 2 / 2 *
          (derivWithin (W 0) (Set.Ici (-x)) (-x) -
            Phi ψ 0 * W 0 (-x))

def sourceCertificate_exercise8_6_v3 : Prop :=
  exercise8_6_noGaussian_v3 ∧ exercise8_6_gaussian_v3

end Kyprianou.Ch08.StageB


