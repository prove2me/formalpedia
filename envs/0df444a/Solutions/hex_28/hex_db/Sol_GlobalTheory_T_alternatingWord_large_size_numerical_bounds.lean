-- Prove2me | solution 1 for GlobalTheory.T.alternatingWord_large_size_numerical_bounds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T04:36:00.903797+00:00
-- url     : https://prove2.me/submissions/16def7fe-4ddd-4e79-9aec-2c2368f7e49e

import Mathlib
import Definitions.hex_f1.hex_52.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AlternatingWordLargeSizeNumericalBounds
import Definitions.hex_a8.hex_32.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_Alternates
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_50.hex_24.Def_Formalism_FrobeniusOrbits_HostCorollaries
import Definitions.hex_30.hex_29.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AlternatingWordLargeSizeNumericalBoundsStatement
import Theorems.hex_43.hex_98.Thm_GlobalTheory_alternatingWord_numerical_bounds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.HTW Formalism.BasicNotions Formalism.FrobeniusOrbits
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (l : ℕ) (B η S M b : ℝ), 11 ≤ l → 100 ≤ B → 0 ≤ η → 0 ≤ S → 2 * η + S ≤ B / 10 → |M - B| ≤ η → |b - B| ≤ η → (M + S) / 2 ≤ b ∧ 2 * ((M + S + η) * (2 * l - 1) / ((l : ℝ) - 1) ^ 2 + 3 + (Real.logb l (2 * (M + S + η)) + 1)) + η + 1 ≤ b := by
  first | exact @GlobalTheory.alternatingWord_numerical_bounds | exact GlobalTheory.alternatingWord_numerical_bounds | (intros; apply GlobalTheory.alternatingWord_numerical_bounds <;> assumption)
end _root_.GlobalTheory.T
