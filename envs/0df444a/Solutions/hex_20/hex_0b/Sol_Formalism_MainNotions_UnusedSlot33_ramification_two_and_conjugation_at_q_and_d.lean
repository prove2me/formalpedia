-- Prove2me | solution 1 for Formalism.MainNotions.UnusedSlot33.ramification_two_and_conjugation_at_q_and_d
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T22:11:20.986737+00:00
-- url     : https://prove2.me/submissions/eba4d7dd-e9fa-4cd1-8155-e53fcc709d0a

import Mathlib
import Definitions.hex_26.hex_b2.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_PointsPropertyOfD7
import Definitions.hex_be.hex_ca.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_RamificationTwoAndConjugationAtQAndD
import Theorems.hex_56.hex_7f.Thm_Formalism_MainNotions_UnusedSlot33_lemma_one_one_of_ramified
import Theorems.hex_4a.hex_33.Thm_Formalism_MainNotions_UnusedSlot33_SlopeTestRemainingChoices_ram_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot33
open NumberField Formalism.FrobeniusOrbits Formalism.BasicNotions Formalism.MainNotions.GlobalTheoryTheory Formalism.TwoAdicCyclotomicDecomposition Ideal
namespace Formalism.MainNotions.UnusedSlot33
theorem _root_.solution (D : D7) : Conclusion1 D :=
  lemma_one_one_of_ramified D (fun p hp => SlopeTestRemainingChoices.ram_iff D p hp)
end Formalism.MainNotions.UnusedSlot33
