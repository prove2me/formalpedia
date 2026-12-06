-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.ssnRep_of_open2
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T03:12:36.550862+00:00
-- url     : https://prove2.me/submissions/0df1929c-c7e2-4d26-a838-f9b9c08b9631

import Definitions.hex_77.hex_32.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJASSnRepTop
import Definitions.hex_33.hex_59.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJASSnRepThtFacts
import Definitions.hex_08.hex_22.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SsnRepOfOpen2
import Theorems.hex_02.hex_86.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Rep_TF_theta_facts_hold
import Theorems.hex_b2.hex_3f.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Rep_ssnRep_of_open
import Theorems.hex_c1.hex_bc.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Rep_theta_facts_hold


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
theorem _root_.solution (hPE : PRho.PRhoExists) (hMC : Core.TC.ModConst) (hLN : Core.TC.LineNonzero)
    (hPoly : Core.TC.PolyRadial ∨ Core.TC.PolyRadialS) : SSnRep :=
  ssnRep_of_open hPE theta_facts_hold hMC hLN hPoly
end Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep
