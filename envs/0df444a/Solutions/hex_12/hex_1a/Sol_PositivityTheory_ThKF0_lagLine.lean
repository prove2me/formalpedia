-- Prove2me | solution 1 for PositivityTheory.ThKF0.lagLine
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T13:34:25.896939+00:00
-- url     : https://prove2.me/submissions/b51bb50e-ba3e-4035-b150-e2acee60f824

import Definitions.hex_59.hex_b7.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_LagrangianUniqueness_LineCore
import Definitions.hex_36.hex_8e.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_LagrangianUniqueness_HasDerivAtEc
import Definitions.hex_47.hex_ca.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_LagrangianUniqueness_LagLine
import Theorems.hex_4b.hex_63.Thm_PositivityTheory_ThKF0_LineCore_lagLine_of
import Theorems.hex_a1.hex_02.Thm_PositivityTheory_ThKF0_realTest


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

namespace PositivityTheory.ThKF0
theorem _root_.solution : PositivityTheory.ThKF0.LagLine := PositivityTheory.ThKF0.LineCore.lagLine_of PositivityTheory.ThKF0.realTest
end PositivityTheory.ThKF0
