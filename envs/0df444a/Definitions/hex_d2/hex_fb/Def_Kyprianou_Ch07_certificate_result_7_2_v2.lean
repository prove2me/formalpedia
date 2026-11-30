-- Prove2me | Definitions.hex_d2.hex_fb.Def_Kyprianou_Ch07_certificate_result_7_2_v2
-- name    : Kyprianou_Ch07_certificate_result_7_2_v2
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-29T22:45:55.810004+00:00
-- url     : https://prove2.me/theorems/d2fb6256-3a6d-5d04-bd05-b578db3235f2
-- title:
--   Full corrected quantified certificate for Theorem 7.2
-- statement:
--   A real Lévy process drifts down for a strictly negative extended mean or a finite positive-jump ratio test with undefined mean; it drifts up for the reflected conditions. A nontrivial process oscillates for finite zero mean or when both undefined-mean tests diverge. The integrated tails start at one and the outer jump magnitudes exceed two.
-- source:
--   Sato, Basic results on Lévy processes (2001), Theorem 5.8, https://ksato.jp/pdf/th5-8.pdf; Kyprianou (2006), Theorem 7.2.

import Mathlib
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_d8.hex_4e.Def_Kyprianou_Ch06_LevyKhintchineTriple
import Definitions.hex_a9.hex_ac.Def_Kyprianou_Ch07_DriftOscillationObservables
import Definitions.hex_ec.hex_58.Def_Kyprianou_Ch07_LevyMeanAndTailTests
import Definitions.hex_0e.hex_b8.Def_Kyprianou_Ch07_LevyTailTestsV2
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

namespace Kyprianou.Ch07

/-- Source-quantified full proposition of driftingOscillatingLevyMeasureCriterionV2. -/
def certificate_result_7_2_v2 : Prop :=
  ∀ {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real)
    (b : Real) (sigma2 : NNReal) (Pi : Measure Real)
    (hX : Kyprianou.Ch06.IsRealLevyProcess P X)
    (hTriplet : Kyprianou.Ch06.IsLevyKhintchineTriplet P X b sigma2 Pi),
    (((positiveMeanPart P X < negativeMeanPart P X) ∨
       (HasUndefinedLevyMean P X ∧ negativeDriftTailTestV2 Pi < ⊤) →
       DriftsToNegInfinity P X) ∧
     ((negativeMeanPart P X < positiveMeanPart P X) ∨
       (HasUndefinedLevyMean P X ∧ positiveDriftTailTestV2 Pi < ⊤) →
       DriftsToPosInfinity P X) ∧
     (((positiveMeanPart P X = negativeMeanPart P X ∧
        positiveMeanPart P X < ⊤) ∨
       (HasUndefinedLevyMean P X ∧
        negativeDriftTailTestV2 Pi = ⊤ ∧
        positiveDriftTailTestV2 Pi = ⊤)) →
       IsNontrivialLevyProcess P X →
       OscillatesAtInfinity P X))

end Kyprianou.Ch07


