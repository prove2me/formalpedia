-- Prove2me | solution 1 for Formalism.MainNotions.UnusedSlot80.SplitP.linear_identity_tail_difference
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T12:35:42.72367+00:00
-- url     : https://prove2.me/submissions/9c2eb40f-10d6-4706-8aef-1af70b64798a

import Definitions.hex_a7.hex_60.Def_Formalism_SharpRestriction_LevelLetterCocycles_FilCrisTriv
import Definitions.hex_aa.hex_cc.Def_Formalism_SharpRestriction_LevelLetterCocycles_MembershipCriterionOfLevelZero
import Definitions.hex_70.hex_cd.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_FrobeniusUniformizerPowDvd
import Definitions.hex_2f.hex_b3.Def_Formalism_SharpRestriction_LevelLetterCocycles_LinearIdentityHeadDifference

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot80 Formalism.MainNotions.UnusedSlot80.SplitP
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.WachCoordinates.Br Formalism.MainNotions.ArcLiftingSetup
namespace Formalism.MainNotions.UnusedSlot80.SplitP
theorem _root_.solution {R M : Type} [CommRing R] [AddCommGroup M] [Module R M] (l π : R) (κ κY M' : ℕ)
    (U X S Z : M) :
    (l ^ κY • (U + π ^ M' • X) - l ^ κ • (S + π ^ M' • Z)) - (l ^ κY • U - l ^ κ • S) =
      π ^ M' • (l ^ κY • X - l ^ κ • Z) := by
  module
end Formalism.MainNotions.UnusedSlot80.SplitP
