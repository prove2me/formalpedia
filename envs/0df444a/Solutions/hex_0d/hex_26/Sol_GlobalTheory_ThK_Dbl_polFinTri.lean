-- Prove2me | solution 1 for GlobalTheory.ThK.Dbl.polFinTri
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T21:46:39.383515+00:00
-- url     : https://prove2.me/submissions/7ac9bc08-fa04-4f3b-adb3-06ea8a057d06

import Definitions.hex_5d.hex_bc.Def_Development_WeilBound_ThetaLifts_LatticeBasics_PairsB
import Definitions.hex_63.hex_76.Def_Development_WeilBound_ThetaLifts_LatticeBasics_PolFin
import Definitions.hex_1a.hex_39.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_TensOfEval
import Definitions.hex_89.hex_aa.Def_Development_WeilBound_CoreStatements_LocalThetaKernels_Locrep
import Definitions.hex_5c.hex_22.Def_Development_WeilBound_ThetaLifts_LatticeBasics_PairsIrrOfArch
import Theorems.hex_50.hex_51.Thm_GlobalTheory_ThK_Dbl_polFin
import Theorems.hex_81.hex_d8.Thm_PositivityTheory_ThKG_pairV


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.Dbl
namespace GlobalTheory.ThK.Dbl
theorem _root_.solution : PolFin := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h => polFin (PositivityTheory.ThKG.pairV h)
end GlobalTheory.ThK.Dbl
