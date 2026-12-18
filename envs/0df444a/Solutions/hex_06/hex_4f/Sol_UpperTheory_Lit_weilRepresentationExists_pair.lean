-- Prove2me | solution 1 for UpperTheory.Lit.weilRepresentationExists_pair
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T21:17:27.148967+00:00
-- url     : https://prove2.me/submissions/356e5638-f1d0-419d-8743-48d32f6cfb65

import Definitions.hex_ba.hex_73.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_WeilPairExistence_WeilEx
import Definitions.hex_b3.hex_19.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__WeilRepresentationExists_e628f4b5824636e8
import Definitions.hex_9d.hex_23.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_WeilRepresentation_WeilEx
import Theorems.hex_20.hex_fa.Thm_PositivityTheory_ThKW_S_weilEx


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperTheory UpperTheory.Lit
namespace UpperTheory.Lit
theorem _root_.solution : GlobalTheory.Published.WeilRepresentationExists := PositivityTheory.ThKW.S.weilEx
end UpperTheory.Lit
