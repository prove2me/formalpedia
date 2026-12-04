-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.lie_group_existence_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T18:22:54.641239+00:00
-- url     : https://prove2.me/submissions/2fdfb08a-ba74-4f04-ad85-329f026fa502

import Definitions.hex_d1.hex_b8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreKLEig
import Definitions.hex_77.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreKLAtMost
import Definitions.hex_7c.hex_a3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreKLIsoAlg
import Definitions.hex_f1.hex_d4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreKLLieGrp
import Definitions.hex_e1.hex_a8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreKLExistsOf
import Definitions.hex_49.hex_b7.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGenTransferKPt
import Definitions.hex_98.hex_0e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGenTransferKAsm
import Definitions.hex_a2.hex_a4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTKLine
import Theorems.hex_04.hex_49.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_KLExOf_lie_existence_of_iso_group
import Theorems.hex_a0.hex_5d.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_lie_existence_of_iso_group
import Theorems.hex_51.hex_e9.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_lie_group_realization


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.Gauge Formalism.FourierDecayAlt.P.CutMP.Gauge.GC
namespace Formalism.FourierDecayAlt.P.CutMP.Gauge.GC
theorem _root_.solution : KLExists := lie_existence_of_iso_group KLIso.lie_algebra_isomorphism_holds lie_group_realization
end Formalism.FourierDecayAlt.P.CutMP.Gauge.GC
