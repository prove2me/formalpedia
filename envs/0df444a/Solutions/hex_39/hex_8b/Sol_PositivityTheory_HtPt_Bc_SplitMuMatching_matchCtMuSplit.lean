-- Prove2me | solution 1 for PositivityTheory.HtPt.Bc.SplitMuMatching.matchCtMuSplit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T22:37:23.27231+00:00
-- url     : https://prove2.me/submissions/5b57882b-2b71-4b44-ad2b-53d427a4771a

import Definitions.hex_6b.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitPlaceTwistedConstantTermMatches
import Definitions.hex_b6.hex_93.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_SplitMuMatching
import Theorems.hex_d3.hex_53.Thm_GlobalTheory_BCT_SplitCtMatch_match_ctMu_of_isSplitAt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

namespace PositivityTheory.HtPt.Bc.SplitMuMatching
theorem _root_.solution : type_of% @GlobalTheory.BCT.SplitCtMatch.match_ctMu_of_isSplitAt := @GlobalTheory.BCT.SplitCtMatch.match_ctMu_of_isSplitAt
end PositivityTheory.HtPt.Bc.SplitMuMatching
