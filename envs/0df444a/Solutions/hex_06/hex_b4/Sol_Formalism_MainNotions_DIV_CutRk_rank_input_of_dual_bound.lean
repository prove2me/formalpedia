-- Prove2me | solution 1 for Formalism.MainNotions.DIV.CutRk.rank_input_of_dual_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T20:10:27.403132+00:00
-- url     : https://prove2.me/submissions/2628a82b-f7f8-4042-8e21-a0bea654bfe1

import Mathlib
import Definitions.hex_fc.hex_ae.Def_Formalism_SharpRestriction_Divisibility_RankTruncation_RkLemmaBridge
import Definitions.hex_95.hex_ba.Def_Formalism_SharpRestriction_Divisibility_ChainOperators_RankInputOfDualBound
import Theorems.hex_88.hex_03.Thm_Formalism_MainNotions_DIV_CutRk_rk_true
import Theorems.hex_b9.hex_ba.Thm_ConditionalKappaBounds_Rk_rank_admissible_of_discriminant


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.MainNotions.DIV Formalism.MainNotions.DIV.CutRk
open Formalism.BasicNotions Formalism.MainNotions
namespace Formalism.MainNotions.DIV.CutRk
theorem _root_.solution (D : D7) (L : SizeData₂ D) (P : ParameterChoice' D L) {nch : NChoice D} (X : LiftErrorLocal.Loc D nch)
    (hT : ConditionalKappaBounds.Rk.DPle D X) (CRd : ℝ) (hC : 6 ≤ CRd) : ThetaNormsAndLinks.CharacterRankDiscriminant D X CRd :=
  ConditionalKappaBounds.Rk.rank_admissible_of_discriminant rk_true D L P X hT CRd hC
end Formalism.MainNotions.DIV.CutRk
