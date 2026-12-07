-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.ssnRep_of_polyS
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T09:32:05.430735+00:00
-- url     : https://prove2.me/submissions/4a1728bf-7788-4ead-8bfb-bef6e5a861e4

import Definitions.hex_81.hex_b4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJATCModConst
import Definitions.hex_87.hex_65.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJATCDatumTransit
import Definitions.hex_d0.hex_52.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJATCLineNonzero
import Definitions.hex_33.hex_59.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJASSnRepThtFacts
import Definitions.hex_08.hex_22.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SsnRepOfOpen2
import Definitions.hex_e8.hex_f5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAPRhoExists
import Definitions.hex_33.hex_b8.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_SRaiseSNorm
import Definitions.hex_e7.hex_86.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_GaugeConstructionHolds
import Definitions.hex_c9.hex_50.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJASSnRepDone
import Theorems.hex_03.hex_ed.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Rep_Core_TC_MC_modular_constancy_holds
import Theorems.hex_50.hex_9c.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Rep_Core_TC_line_nonvanishing_holds
import Theorems.hex_28.hex_b4.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Rep_ssnRep_of_open2
import Theorems.hex_e1.hex_79.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_rho_projection_existence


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
theorem _root_.solution (h : Core.TC.PolyRadialS) : SSnRep :=
  ssnRep_of_open2 rho_projection_existence Core.TC.MC.modular_constancy_holds Core.TC.line_nonvanishing_holds (Or.inr h)
end Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep
