-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.fourth_expansion_of_parts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T19:50:36.820149+00:00
-- url     : https://prove2.me/submissions/c3efbb5f-d0c6-4e26-8ead-364b30bffcd1

import Definitions.hex_7b.hex_0c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_IsotropicNormalFormFullStatement
import Definitions.hex_93.hex_8b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LeadingTermVectorIdentity
import Theorems.hex_47.hex_ec.Thm_Formalism_FourierDecayAlt_P_SignAntidiagonal_fourth_expansion_of_parts


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

namespace Formalism.FourierDecayAlt.P
theorem _root_.solution : Formalism.FourierDecayAlt.C3.ExpansionFourthCaseFromComponents :=
  Formalism.FourierDecayAlt.P.SignAntidiagonal.fourth_expansion_of_parts
end Formalism.FourierDecayAlt.P
