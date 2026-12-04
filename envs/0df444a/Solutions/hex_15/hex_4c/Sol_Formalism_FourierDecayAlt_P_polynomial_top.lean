-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.polynomial_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T13:21:00.987215+00:00
-- url     : https://prove2.me/submissions/d7152c91-4e46-441c-9184-8dec7b94c648

import Definitions.hex_fe.hex_5c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PolyTopOf
import Definitions.hex_6f.hex_25.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RaisingLoweringRelations
import Theorems.hex_eb.hex_92.Thm_Formalism_FourierDecayAlt_P_VandermondePolynomialIntegral_raising_lowering_relations
import Theorems.hex_5e.hex_76.Thm_Formalism_FourierDecayAlt_P_VandermondePolynomialIntegral_polyTop_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P
namespace Formalism.FourierDecayAlt.P
theorem _root_.solution : PBN.PolyTop := VandermondePolynomialIntegral.polyTop_of VandermondePolynomialIntegral.raising_lowering_relations
end Formalism.FourierDecayAlt.P
