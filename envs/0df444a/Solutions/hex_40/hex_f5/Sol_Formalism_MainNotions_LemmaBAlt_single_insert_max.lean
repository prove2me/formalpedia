-- Prove2me | solution 1 for Formalism.MainNotions.LemmaBAlt.single_insert_max
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T21:22:43.125837+00:00
-- url     : https://prove2.me/submissions/815d48f7-b0a4-4428-880b-02c260620b63

import Definitions.hex_7e.hex_61.Def_Formalism_SharpRestriction_GrowthBounds_StatementOfDegreeAndBound
import Definitions.hex_f2.hex_c4.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_DividedPowerZeroOfGlActionZero
import Definitions.hex_5b.hex_89.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_ExteriorWedgeSqZero
import Theorems.hex_79.hex_c0.Thm_Formalism_MainNotions_LemmaBAlt_w_eq_Wop
import Theorems.hex_a5.hex_d6.Thm_Formalism_MainNotions_LemmaBAlt_sg_top
import Theorems.hex_ac.hex_4d.Thm_Formalism_MainNotions_LemmaBAlt_w_single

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
variable {k : ℕ} {A : Type*} [CommRing A]
namespace Formalism.MainNotions.LemmaBAlt
theorem _root_.solution (b : Fin k) (I : Finset (Fin k)) (hb : ∀ x ∈ I, x < b) (c : A) :
    (Pi.single (insert b I) c : Finset (Fin k) → A) = Wop (Pi.single b 1) (Pi.single I c) := by
  rw [← w_eq_Wop, w_single, if_neg (fun h => lt_irrefl b (hb b h)), sg_top b I hb, one_mul]
end Formalism.MainNotions.LemmaBAlt
