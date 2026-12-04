-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.JA.jAdjTrQQ_of_open
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T12:53:20.887543+00:00
-- url     : https://prove2.me/submissions/4347b9db-cca5-4e2c-b59e-fb80bc931617

import Definitions.hex_a0.hex_bf.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAQQ
import Definitions.hex_6a.hex_60.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAAsm
import Definitions.hex_b7.hex_6d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAFFStable
import Definitions.hex_7d.hex_86.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAQQOpen
import Theorems.hex_0b.hex_4d.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_jAdjTrQQ_of_leaves
import Theorems.hex_f2.hex_92.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_quadratic_assembly_holds
import Theorems.hex_d6.hex_d2.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_smooth_forms_stability_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.JA
open Formalism.FourierDecayAlt.P.CutMP
namespace Formalism.FourierDecayAlt.P.CutMP.JA
theorem _root_.solution (h1 : JDHatOpQQ) (h7 : JABddOpQQ) (h11 : JAStarOp) (h12 : JAGroupAdj) (h13 : JALocCC) :
    JAdjTrQQ :=
  jAdjTrQQ_of_leaves quadratic_assembly_holds h1 h7 h11 h12 h13 smooth_forms_stability_holds
end Formalism.FourierDecayAlt.P.CutMP.JA
