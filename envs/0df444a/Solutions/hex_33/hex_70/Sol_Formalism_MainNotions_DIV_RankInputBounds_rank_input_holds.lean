-- Prove2me | solution 1 for Formalism.MainNotions.DIV.RankInputBounds.rank_input_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T22:18:17.378326+00:00
-- url     : https://prove2.me/submissions/d54bb7bc-b4ab-49fb-9939-315972e61e96

import Definitions.hex_f4.hex_94.Def_Formalism_SharpRestriction_Divisibility_ModuliIntegralCharts
import Definitions.hex_95.hex_ba.Def_Formalism_SharpRestriction_Divisibility_ChainOperators_RankInputOfDualBound
import Definitions.hex_c5.hex_fc.Def_Formalism_SharpRestriction_Divisibility_ChainOperators_RankInputBounds
import Theorems.hex_29.hex_fc.Thm_Formalism_MainNotions_DIV_RankInputBounds_rank_input_of_signature

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.MainNotions.DIV Formalism.MainNotions.DIV.RankInputBounds
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.ModuliIntegralCharts
namespace Formalism.MainNotions.DIV.RankInputBounds
theorem _root_.solution (D : D7) (L : SizeData₂ D) (P : ParameterChoice' D L) {nch : NChoice D} (X : LiftErrorLocal.Loc D nch) (CRd : ℝ) (hC : 6 ≤ CRd) :
    ThetaNormsAndLinks.CharacterRankDiscriminant D X CRd :=
  rank_input_of_signature D L P X X.sig_le CRd hC
end Formalism.MainNotions.DIV.RankInputBounds
