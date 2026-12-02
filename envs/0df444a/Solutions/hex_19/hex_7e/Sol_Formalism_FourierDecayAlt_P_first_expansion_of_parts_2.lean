-- Prove2me | solution 2 for Formalism.FourierDecayAlt.P.first_expansion_of_parts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T10:13:25.218358+00:00
-- url     : https://prove2.me/submissions/2a6df9f8-20a7-45c6-a07d-a7bfc04b2091

import Definitions.hex_7b.hex_0c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_IsotropicNormalFormFullStatement
import Definitions.hex_93.hex_8b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LeadingTermVectorIdentity
import Theorems.hex_74.hex_79.Thm_Formalism_FourierDecayAlt_P_SignAntidiagonal_first_expansion_of_parts


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

namespace Formalism.FourierDecayAlt.P
theorem _root_.solution : Formalism.FourierDecayAlt.C3.ExpansionFirstCaseFromComponents :=
  Formalism.FourierDecayAlt.P.SignAntidiagonal.first_expansion_of_parts
end Formalism.FourierDecayAlt.P
