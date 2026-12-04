-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.En.bessel_folding_at_built_place
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T00:18:12.140456+00:00
-- url     : https://prove2.me/submissions/87ef553e-0136-4acc-b5b6-de047b0e42b0

import Definitions.hex_8b.hex_a8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutEnAsm
import Definitions.hex_a7.hex_37.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutEnFoldRev
import Definitions.hex_52.hex_83.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutEnAdmLen
import Definitions.hex_38.hex_d3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutEnBesselFold
import Definitions.hex_bb.hex_fb.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutEnCVInCC
import Definitions.hex_79.hex_e3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_L2BoundAtBuiltPlaceHolds
import Definitions.hex_10.hex_d0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutEnBetaFrame
import Definitions.hex_2c.hex_da.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutEnergyTr
import Theorems.hex_44.hex_28.Thm_Formalism_FourierDecayAlt_P_CutMP_En_besselFoldBuilt_of
import Theorems.hex_af.hex_ec.Thm_Formalism_FourierDecayAlt_P_CutMP_En_coefficient_vector_in_L2_class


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
namespace En
theorem _root_.solution : En.BesselFoldBuilt := En.besselFoldBuilt_of En.coefficient_vector_in_L2_class
end En
end Formalism.FourierDecayAlt.P.CutMP
