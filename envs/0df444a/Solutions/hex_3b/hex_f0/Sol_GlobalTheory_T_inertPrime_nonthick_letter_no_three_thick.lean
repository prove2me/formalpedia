-- Prove2me | solution 1 for GlobalTheory.T.inertPrime_nonthick_letter_no_three_thick
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T15:47:42.304407+00:00
-- url     : https://prove2.me/submissions/b8590233-0f18-41a2-ae78-0babad35052b

import Mathlib
import Definitions.hex_33.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_InertPrimeNonthickLetterNoThreeThick
import Definitions.hex_a8.hex_32.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_Alternates
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_50.hex_24.Def_Formalism_FrobeniusOrbits_HostCorollaries
import Definitions.hex_44.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_InertPrimeNonthickLetterNoThreeThickStatement
import Theorems.hex_46.hex_88.Thm_GlobalTheory_HTW_InertWord_inert_nothree_nonthick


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
theorem _root_.solution : ∀ {R : Ranks} (H : Host R) (τ φ : R.GG), 3 ≤ H.Lw → φ.1.2 = -1 → ¬ (φ = R.cc ∧ Thick H τ) → NoThree (fun i : ZMod (orderOf φ) => Thick H (letter τ φ i)) ∧ ∃ i : ZMod (orderOf φ), ¬ Thick H (letter τ φ i) := by
  first | exact @GlobalTheory.HTW.InertWord.inert_nothree_nonthick | exact GlobalTheory.HTW.InertWord.inert_nothree_nonthick | (intros; apply GlobalTheory.HTW.InertWord.inert_nothree_nonthick <;> assumption)
end _root_.GlobalTheory.T
