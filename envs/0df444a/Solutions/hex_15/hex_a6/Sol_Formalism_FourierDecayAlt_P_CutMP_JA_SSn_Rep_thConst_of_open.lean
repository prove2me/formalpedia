-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.thConst_of_open
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-05T19:44:45.794478+00:00
-- url     : https://prove2.me/submissions/6129c9f2-b437-4e29-b310-6c3e93833d4d

import Definitions.hex_61.hex_b8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJASSnRepAsm
import Definitions.hex_b3.hex_55.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJASSnRepDatumUnit
import Definitions.hex_5a.hex_39.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJASSnRepCoreAsm
import Definitions.hex_c4.hex_bf.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJASSnRepThConstAsm
import Definitions.hex_3e.hex_59.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJASSnRepThConstAsmS
import Definitions.hex_37.hex_1a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJASSnRepPolyFinish
import Definitions.hex_6c.hex_de.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAGaugeLines
import Definitions.hex_0a.hex_c0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAGQQSSF
import Definitions.hex_49.hex_b7.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJASSPointwise
import Definitions.hex_de.hex_30.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJASSEntry
import Definitions.hex_77.hex_32.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJASSnRepTop
import Theorems.hex_bb.hex_26.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Rep_Core_TC_polynomial_finish_holds
import Theorems.hex_ab.hex_fb.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Rep_Core_TC_theta_constancy_assembly
import Theorems.hex_b8.hex_95.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Rep_Core_TC_theta_constancy_assembly_scalar


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.JA Formalism.FourierDecayAlt.P.CutMP.JA.SSn Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep
namespace Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep
theorem _root_.solution (hMC : Core.TC.ModConst) (hLN : Core.TC.LineNonzero)
    (hPoly : Core.TC.PolyRadial ∨ Core.TC.PolyRadialS) : Core.ThConst := by
  rcases hPoly with h | h
  · exact Core.TC.theta_constancy_assembly h hMC hLN Core.TC.polynomial_finish_holds
  · exact Core.TC.theta_constancy_assembly_scalar h hMC hLN Core.TC.polynomial_finish_holds
end Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep
