-- Prove2me | solution 2 for Formalism.FourierDecayAlt.P.CutBP.nFTopFormAll_of_ptw
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T02:17:48.695599+00:00
-- url     : https://prove2.me/submissions/f650b767-11b8-482b-b8cc-698979eac854

import Definitions.hex_9a.hex_fd.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutNFTopFormTDMAll
import Definitions.hex_27.hex_22.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_cut_TypeNormMeas_Proof
import Definitions.hex_73.hex_e0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DominatedL2TruncationBoundHolds
import Definitions.hex_87.hex_70.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutNFTopForm
import Definitions.hex_b6.hex_bc.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutNFTopFormDone
import Theorems.hex_dc.hex_5b.Thm_Formalism_FourierDecayAlt_P_CutBP_top_domination_measurable_compact
import Theorems.hex_1e.hex_10.Thm_Formalism_FourierDecayAlt_P_CutBP_nFTopFormAll_of
import Theorems.hex_a0.hex_f5.Thm_Formalism_FourierDecayAlt_P_CutBP_nfApxDomAll_of_ptw


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutBP
namespace Formalism.FourierDecayAlt.P.CutBP
theorem _root_.solution (hP : NFDomPtw) : NFTopFormAll :=
  nFTopFormAll_of top_domination_measurable_compact (nfApxDomAll_of_ptw hP)
end Formalism.FourierDecayAlt.P.CutBP
