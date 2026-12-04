-- Prove2me | solution 1 for Formalism.IndefR.CxPass.steps3
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T20:20:14.222153+00:00
-- url     : https://prove2.me/submissions/172d3c97-0c27-4ded-8328-e5f4c78c3614

import Mathlib
import Definitions.hex_89.hex_6a.Def_Formalism_LocalToGlobal_IndefiniteReal_CutPassage3SOfSteps
import Definitions.hex_8d.hex_66.Def_Formalism_LocalToGlobal_IndefiniteReal_RhoSpec
import Definitions.hex_f4.hex_5e.Def_Formalism_LocalToGlobal_IndefiniteReal_MajorantAtBaseEqInnerOfPackage
import Definitions.hex_ec.hex_34.Def_Formalism_LocalToGlobal_IndefiniteReal_RowGSurj
import Definitions.hex_89.hex_4b.Def_Formalism_LocalToGlobal_IndefiniteReal_PGoodOfRho
import Definitions.hex_ff.hex_49.Def_Formalism_LocalToGlobal_IndefiniteReal_CutPassage3
import Theorems.hex_74.hex_a9.Thm_Formalism_IndefR_CxPass_In3_pFrames
import Theorems.hex_5a.hex_38.Thm_Formalism_IndefR_CxPass_In3_pGLat_of
import Theorems.hex_3a.hex_8c.Thm_Formalism_IndefR_CxPass_In3_pGood_of
import Theorems.hex_53.hex_3f.Thm_Formalism_IndefR_CxPass_In3_pJ
import Theorems.hex_b4.hex_74.Thm_Formalism_IndefR_CxPass_In3_pJt
import Theorems.hex_b0.hex_e4.Thm_Formalism_IndefR_CxPass_In3_pLat_of
import Theorems.hex_07.hex_4c.Thm_Formalism_IndefR_CxPass_In3_pMet_of
import Theorems.hex_cc.hex_fc.Thm_Formalism_IndefR_CxPass_In3_pRange
import Theorems.hex_e6.hex_a3.Thm_Formalism_IndefR_CxPass_In3_pRho
import Theorems.hex_f2.hex_e4.Thm_Formalism_IndefR_CxPass_In3_pSand_of
import Theorems.hex_96.hex_43.Thm_Formalism_IndefR_CxPass_In3_pUni_of
import Theorems.hex_7f.hex_92.Thm_Formalism_IndefR_CxPass_In_pFrames
import Theorems.hex_fd.hex_b2.Thm_Formalism_IndefR_CxPass_In_pGLat_of
import Theorems.hex_b5.hex_5f.Thm_Formalism_IndefR_CxPass_In_pGood_of
import Theorems.hex_20.hex_e4.Thm_Formalism_IndefR_CxPass_In_pJ
import Theorems.hex_15.hex_5d.Thm_Formalism_IndefR_CxPass_In_pJt
import Theorems.hex_87.hex_fc.Thm_Formalism_IndefR_CxPass_In_pLat_of
import Theorems.hex_46.hex_fc.Thm_Formalism_IndefR_CxPass_In_pMet_of
import Theorems.hex_5b.hex_32.Thm_Formalism_IndefR_CxPass_In_pRange
import Theorems.hex_db.hex_c1.Thm_Formalism_IndefR_CxPass_In_pRho
import Theorems.hex_d1.hex_4a.Thm_Formalism_IndefR_CxPass_In_pSand_of
import Theorems.hex_4a.hex_64.Thm_Formalism_IndefR_CxPass_In_pUni_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.IndefR Formalism.IndefR.CxPass
namespace Formalism.IndefR.CxPass
theorem _root_.solution : Steps3 := fun _ _ _ _ _ _ _ _ _ _ _ _ I =>
  ⟨I.pRho, I.pJ, I.pRange, I.pMet_of I.pJt I.pJ, I.pFrames, I.pUni_of I.pJt I.pRho, I.pLat_of I.pJt,
    I.pGLat_of I.pJt I.pRho, I.pSand_of I.pJt I.pJ I.pRho I.pRange, fun _ _ _ _ _ _ τ => I.pGood_of I.pJt I.pRho τ⟩
end Formalism.IndefR.CxPass
