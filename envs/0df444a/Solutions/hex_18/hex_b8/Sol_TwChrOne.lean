-- Prove2me | solution 1 for TwChrOne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T12:34:24.973918+00:00
-- url     : https://prove2.me/submissions/44972a1c-9999-4df1-a3b4-c71b1341ba7f

import Definitions.hex_12.hex_d7.Def_Formalism_PeriodIntegrals_TwChrOne
import Definitions.hex_c6.hex_d6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TwistedCharacterOne_TwChrOneMain
import Definitions.hex_01.hex_fb.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_TwChrOne
import Theorems.hex_05.hex_6e.Thm_PI_TwChrOne_Pf_twChrOne_main


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem _root_.solution : PI.TwChrOne.TwChrOne := PI.TwChrOne.Pf.twChrOne_main
