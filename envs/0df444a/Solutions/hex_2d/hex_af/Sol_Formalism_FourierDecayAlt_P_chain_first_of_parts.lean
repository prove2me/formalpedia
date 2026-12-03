-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.chain_first_of_parts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T05:22:15.491708+00:00
-- url     : https://prove2.me/submissions/f5d79c25-0e16-42e5-b297-711d4bf38d29

import Definitions.hex_7b.hex_0c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_IsotropicNormalFormFullStatement
import Definitions.hex_93.hex_8b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LeadingTermVectorIdentity
import Theorems.hex_55.hex_aa.Thm_Formalism_FourierDecayAlt_P_SignAntidiagonal_chain_first_of_parts


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

namespace Formalism.FourierDecayAlt.P
theorem _root_.solution : Formalism.FourierDecayAlt.C3.LastColumnChainFromComponents :=
  Formalism.FourierDecayAlt.P.SignAntidiagonal.chain_first_of_parts
end Formalism.FourierDecayAlt.P
