-- Prove2me | solution 1 for PositivityTheory.RgBcC.lef_of_kChain
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-18T11:14:58.025563+00:00
-- url     : https://prove2.me/submissions/90a6c25c-9bb7-465a-9111-1f437f161d75

import Definitions.hex_5b.hex_8f.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_LefTop
import Definitions.hex_8b.hex_7b.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_WaveFinal
import Definitions.hex_9e.hex_6a.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_LefOfKChain
import Theorems.hex_60.hex_d8.Thm_PositivityTheory_RgBcC_lef_top
import Theorems.hex_55.hex_c4.Thm_PositivityTheory_RgBcC_wave_existence_speed_multiplicity


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.RgBcC
namespace PositivityTheory.RgBcC
theorem _root_.solution (hC : LfSt.KChain) : Lef :=
  lef_top wave_existence_speed_multiplicity.1 wave_existence_speed_multiplicity.2.1 wave_existence_speed_multiplicity.2.2.1 wave_existence_speed_multiplicity.2.2.2 hC
end PositivityTheory.RgBcC
