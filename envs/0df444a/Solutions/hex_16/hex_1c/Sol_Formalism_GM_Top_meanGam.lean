-- Prove2me | solution 1 for Formalism.GM.Top.meanGam
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-25T05:15:10.330407+00:00
-- url     : https://prove2.me/submissions/d974814a-e45b-47bc-99f1-912463470096

import Definitions.hex_07.hex_bf.Def_Formalism_MahlerMeasure_MahlerMeasureProofs_BadCrit
import Definitions.hex_f6.hex_bc.Def_Formalism_MahlerMeasure_MahlerMeasureProofs_MeanGam
import Definitions.hex_82.hex_c7.Def_Formalism_MahlerMeasure_GamLead
import Definitions.hex_dc.hex_bf.Def_Formalism_MahlerMeasure_CoarseLevelSlackInequalities
import Definitions.hex_93.hex_e5.Def_Formalism_MahlerMeasure_FinalT
import Theorems.hex_da.hex_95.Thm_Formalism_GM_Top_gamDeg
import Theorems.hex_c6.hex_fe.Thm_Formalism_GM_Top_gamInt
import Theorems.hex_6f.hex_23.Thm_Formalism_GM_Top_gamLead
import Theorems.hex_7e.hex_c4.Thm_Formalism_GM_Top_windowFullAP
import Theorems.hex_ea.hex_dc.Thm_Formalism_GM_meanGam_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.GM Formalism.GM.Top
open Formalism.GM
namespace Formalism.GM.Top
theorem _root_.solution : M.MeanGam := meanGam_of gamDeg gamLead gamInt windowFullAP
end Formalism.GM.Top
