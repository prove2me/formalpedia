-- Prove2me | solution 1 for Formalism.MainNotions.UnusedSlot33.points_property_of_d7
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T22:35:04.119238+00:00
-- url     : https://prove2.me/submissions/114315d5-01cc-4eb8-98ad-9f56ee3e4671

import Mathlib
import Definitions.hex_96.hex_a2.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_NoThreeConsecutiveThickPlaces
import Definitions.hex_19.hex_58.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_HostFacts
import Definitions.hex_26.hex_b2.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_PointsPropertyOfD7
import Theorems.hex_eb.hex_cc.Thm_Formalism_MainNotions_UnusedSlot33_inertPart_holds
import Theorems.hex_fe.hex_99.Thm_Formalism_MainNotions_UnusedSlot33_lemma_one_three_of_inert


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
open scoped Pointwise
open Formalism.MainNotions.UnusedSlot33.SlopeTestRemainingChoices
namespace Formalism.MainNotions.UnusedSlot33
theorem _root_.solution (D : D7) : PointsLemma D := lemma_one_three_of_inert D (inertPart_holds D)
end Formalism.MainNotions.UnusedSlot33
