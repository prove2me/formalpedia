-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.modelPlaceBuilt2_of_SSnRep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-07T18:35:21.016188+00:00
-- url     : https://prove2.me/submissions/814a897f-e19a-4e3a-b0ee-356a931bb8eb

import Definitions.hex_eb.hex_30.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreDone
import Definitions.hex_a6.hex_92.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTRRotK
import Definitions.hex_e7.hex_86.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_GaugeConstructionHolds
import Theorems.hex_fc.hex_bf.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_rotation_K_invariance_holds
import Theorems.hex_e4.hex_f8.Thm_Formalism_FourierDecayAlt_P_CutMP_modelPlaceBuilt2_of_rotK


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP
namespace Formalism.FourierDecayAlt.P.CutMP
theorem _root_.solution (hJ : JfSmoothDS) (h : JA.SSn.SSnRep) : Formalism.FourierDecayAlt.JCT.ModelPlaceBuilt2 :=
  modelPlaceBuilt2_of_rotK hJ Gauge.GC.rotation_K_invariance_holds h
end Formalism.FourierDecayAlt.P.CutMP
