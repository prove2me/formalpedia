-- Prove2me | solution 1 for UpperTheory.Esk.holWC
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-19T01:13:22.815059+00:00
-- url     : https://prove2.me/submissions/1035c995-1f31-406a-b3d8-0fbfbb41e3c2

import Definitions.hex_6a.hex_7b.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_FinalH
import Definitions.hex_79.hex_33.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_PfGTerm
import Definitions.hex_04.hex_23.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_RealArchimedeanBounds_DCount
import Definitions.hex_86.hex_10.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_RealArchimedeanBounds_DRepsP
import Definitions.hex_2e.hex_bf.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_MixSeedOf
import Theorems.hex_eb.hex_e3.Thm_P2M_UpperTheory_Esk_dGood__970524119432
import Theorems.hex_c9.hex_d5.Thm_P2M_UpperTheory_Esk_dTwo__3eb567b01e6b
import Theorems.hex_f1.hex_8d.Thm_UpperTheory_Esk_dAx
import Theorems.hex_5c.hex_1e.Thm_UpperTheory_Esk_dReps
import Theorems.hex_c9.hex_27.Thm_UpperTheory_Esk_holWC_of
import Theorems.hex_4a.hex_7f.Thm_UpperTheory_Esk_pf_GTerm
import Theorems.hex_fe.hex_51.Thm_UpperTheory_Esk_s_GCh
import Theorems.hex_aa.hex_7c.Thm_UpperTheory_Esk_s_GMod
import Theorems.hex_07.hex_6b.Thm_UpperTheory_Esk_s_GUnit


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperTheory UpperTheory.Esk
namespace UpperTheory.Esk
theorem _root_.solution : HolWC := holWC_of dAx dTwo' dGood' dReps (pf_GTerm s_GCh s_GUnit s_GMod)
end UpperTheory.Esk
