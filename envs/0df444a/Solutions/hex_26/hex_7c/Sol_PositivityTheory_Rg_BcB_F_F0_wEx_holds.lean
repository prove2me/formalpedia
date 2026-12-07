-- Prove2me | solution 1 for PositivityTheory.Rg.BcB.F.F0.wEx_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:34:35.623331+00:00
-- url     : https://prove2.me/submissions/dac97c14-e99a-406a-9a8b-a8304e380e50

import Definitions.hex_09.hex_1d.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_HyperbolicEntryBounds_AllLeavesMono
import Definitions.hex_73.hex_01.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_FrameReading_MemLeafListOfAllLeaves
import Definitions.hex_84.hex_26.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_HyperbolicEntryBounds_WExFinal
import Theorems.hex_39.hex_f5.Thm_PositivityTheory_Rg_BcB_F_F0_wEx_of
import Theorems.hex_63.hex_32.Thm_PositivityTheory_Rg_BcB_F_Tail_joinType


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
theorem _root_.solution : WEx := wEx_of PositivityTheory.Rg.BcB.F.Tail.joinType
end PositivityTheory.Rg.BcB.F.F0
