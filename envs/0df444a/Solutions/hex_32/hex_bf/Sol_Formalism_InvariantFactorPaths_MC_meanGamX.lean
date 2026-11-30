-- Prove2me | solution 1 for Formalism.InvariantFactorPaths.MC.meanGamX
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T08:33:59.644987+00:00
-- url     : https://prove2.me/submissions/d91ee84c-365e-4210-bcf5-acf39e79957f

import Definitions.hex_2b.hex_fc.Def_Formalism_PolynomialDimension_ChainOrderLetters
import Definitions.hex_e4.hex_6d.Def_Formalism_ThetaLogCoordinates_PartnerMeanCoordinates_PartnerMeanProofs_TheoremMCKap7
import Definitions.hex_9c.hex_90.Def_Formalism_ThetaLogCoordinates_PartnerMeanCoordinates_PartnerMeanProofs_NatLogLeOfLe
import Definitions.hex_58.hex_17.Def_Formalism_ThetaLogCoordinates_PartnerMeanCoordinates_PartnerMeanProofs_GammaZeroIntegral
import Definitions.hex_d5.hex_ee.Def_Formalism_ThetaLogCoordinates_PartnerMeanCoordinates_PartnerMeanProofs_TheoremMXBOfPoint
import Definitions.hex_ab.hex_c4.Def_Formalism_ThetaLogCoordinates_PartnerMeanCoordinates_PartnerMeanProofs_GramHypothesisOfLogBound
import Theorems.hex_da.hex_95.Thm_Formalism_GM_Top_gamDeg
import Theorems.hex_6f.hex_23.Thm_Formalism_GM_Top_gamLead
import Theorems.hex_7e.hex_c4.Thm_Formalism_GM_Top_windowFullAP
import Theorems.hex_e5.hex_de.Thm_Formalism_GM_gamma_degree_bound
import Theorems.hex_13.hex_88.Thm_Formalism_GM_gamma_leading_term
import Theorems.hex_ec.hex_44.Thm_Formalism_InvariantFactorPaths_MC_gamma_integral_holds
import Theorems.hex_bb.hex_87.Thm_Formalism_InvariantFactorPaths_MC_meanGamX_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.InvariantFactorPaths Formalism.InvariantFactorPaths.MC
open Formalism.GM Formalism.GM.M Formalism.GM.TM Formalism.CountingSumsFrames Formalism.InvariantFactorPaths.PW Formalism.InvariantFactorPaths.L4 MvPolynomial Finset
namespace Formalism.InvariantFactorPaths.MC
theorem _root_.solution : MeanGamX :=
  meanGamX_of (by first | exact Formalism.GM.gamma_degree_bound | exact Formalism.GM.Top.gamDeg)
    (by first | exact Formalism.GM.gamma_leading_term | exact Formalism.GM.Top.gamLead)
    (by first | exact Formalism.InvariantFactorPaths.MC.gamma_integral_holds | exact Formalism.InvariantFactorPaths.MC.Top.gamIntC)
    (by first | exact Formalism.GM.Top.windowFullAP | exact Top.windowFullAP)
end Formalism.InvariantFactorPaths.MC
