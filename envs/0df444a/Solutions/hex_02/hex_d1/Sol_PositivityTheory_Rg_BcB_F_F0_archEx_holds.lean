-- Prove2me | solution 1 for PositivityTheory.Rg.BcB.F.F0.archEx_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-18T12:21:04.500949+00:00
-- url     : https://prove2.me/submissions/050634ea-11a7-4a5f-8c45-67da160d5f70

import Definitions.hex_fc.hex_10.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_HyperbolicEntryBounds_ArchPlug
import Definitions.hex_95.hex_55.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_HeckeFubiniCompatibility_PCompat
import Definitions.hex_fe.hex_f8.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_HyperbolicEntryBounds_ArchFinal
import Theorems.hex_33.hex_52.Thm_PositivityTheory_Rg_BcB_CG_compatEx
import Theorems.hex_e4.hex_ca.Thm_PositivityTheory_Rg_BcB_F_F0_archEx_of_compat


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.F PositivityTheory.Rg.BcB.F.F0
namespace PositivityTheory.Rg.BcB.F.F0
theorem _root_.solution : PositivityTheory.Rg.BcB.F.ArchEx := archEx_of_compat PositivityTheory.Rg.BcB.CG.compatEx
end PositivityTheory.Rg.BcB.F.F0
