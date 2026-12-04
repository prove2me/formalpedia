-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.JA.SA.sAExh_of_smooth
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T01:09:58.260105+00:00
-- url     : https://prove2.me/submissions/835b2958-a534-4ded-8553-988cde9c176d

import Definitions.hex_56.hex_bd.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJASAPairLACAsm
import Definitions.hex_8b.hex_b3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJASAPairLACBump
import Definitions.hex_bb.hex_49.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJASAPairLACInt
import Definitions.hex_43.hex_cc.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJASAPairLACHaarPos
import Definitions.hex_ff.hex_9f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJASAPairLACInv
import Definitions.hex_db.hex_86.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJASAPairLExhAll
import Theorems.hex_82.hex_99.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SA_avgCutoff_of_smooth
import Theorems.hex_89.hex_14.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SA_sAExh_of_avgCutoff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.JA Formalism.FourierDecayAlt.P.CutMP.JA.SA
namespace Formalism.FourierDecayAlt.P.CutMP.JA.SA
theorem _root_.solution (h : ACSmooth) : SAExh :=
  sAExh_of_avgCutoff (avgCutoff_of_smooth h)
end Formalism.FourierDecayAlt.P.CutMP.JA.SA
