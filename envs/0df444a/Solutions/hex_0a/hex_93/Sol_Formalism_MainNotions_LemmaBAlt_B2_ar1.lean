-- Prove2me | solution 1 for Formalism.MainNotions.LemmaBAlt.B2.ar1
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T13:03:29.406354+00:00
-- url     : https://prove2.me/submissions/acb8f6c3-0b3b-4fad-82e9-e36a3a187a82

import Definitions.hex_7e.hex_61.Def_Formalism_SharpRestriction_GrowthBounds_StatementOfDegreeAndBound
import Definitions.hex_3a.hex_22.Def_Lemmata_GeneralBFactLeftFurther_Imports
import Definitions.hex_b5.hex_06.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_EqEmptyIffSplit

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
open Formalism Formalism.MainNotions Formalism.MainNotions.LemmaBAlt
open Formalism.MainNotions.LemmaBAlt.B2
variable {σ : Type*} {R : Type*} [CommRing R] {wv : σ → ℕ} {r K : ℕ}
namespace Formalism.MainNotions.LemmaBAlt.B2
theorem _root_.solution {d d' w om : ℕ} (h : d' ≤ d + 1) (hw : w ≤ om) : d' * w ≤ om + d * (om + 1) := by
  calc d' * w ≤ (d + 1) * om := Nat.mul_le_mul h hw
    _ = om + d * om := by ring
    _ ≤ om + d * (om + 1) := by nlinarith
end Formalism.MainNotions.LemmaBAlt.B2
