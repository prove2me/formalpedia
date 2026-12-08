-- Prove2me | solution 1 for PositivityTheory.Rg.BcB.CG.actVal_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-08T17:07:14.126043+00:00
-- url     : https://prove2.me/submissions/fa84eeef-d565-4ea4-bf4c-e929340b59a5

import Definitions.hex_c5.hex_63.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_HeckeFubiniCompatibility_SmoothOfHolds
import Definitions.hex_8b.hex_7b.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_WaveFinal
import Definitions.hex_0e.hex_14.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_InfinitesimalCharacterGL_HasInfCharGLIff
import Definitions.hex_6e.hex_ab.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_EigArch
import Theorems.hex_55.hex_c4.Thm_PositivityTheory_RgBcC_wave_existence_speed_multiplicity
import Theorems.hex_fe.hex_41.Thm_PositivityTheory_Rg_BcB_CG_actVal_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.CG
namespace PositivityTheory.Rg.BcB.CG
theorem _root_.solution : ActVal := actVal_of PositivityTheory.RgBcC.wave_existence_speed_multiplicity.2.2.2
end PositivityTheory.Rg.BcB.CG
