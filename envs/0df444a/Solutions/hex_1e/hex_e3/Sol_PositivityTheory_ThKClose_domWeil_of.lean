-- Prove2me | solution 1 for PositivityTheory.ThKClose.domWeil_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T08:54:23.987079+00:00
-- url     : https://prove2.me/submissions/815ad075-2226-4a76-837f-94e32db5e229

import Definitions.hex_2c.hex_6a.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_Factor
import Definitions.hex_1b.hex_47.Def_Development_WeilBound_ThetaLifts_FrameEstimates_TowerRallisLemma
import Definitions.hex_02.hex_42.Def_Development_WeilBound_ThetaLifts_FrameEstimates_HodgeTateFromSandwich
import Definitions.hex_f9.hex_d9.Def_Development_WeilBound_ThetaLifts_WeilDomination_DomWeilOf
import Theorems.hex_9a.hex_7e.Thm_PositivityTheory_ThKEst_domWeil_of_U


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.ThKClose
namespace PositivityTheory.ThKClose
theorem _root_.solution (h : PositivityTheory.ThKEst.DomWeilU) : PositivityTheory.ThKEst.DomWeil := PositivityTheory.ThKEst.domWeil_of_U h
end PositivityTheory.ThKClose
