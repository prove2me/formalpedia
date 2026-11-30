-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.third_clause_of_parts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T08:50:54.710649+00:00
-- url     : https://prove2.me/submissions/b4c3fb55-aafc-4960-af66-55a2c0ca28f9

import Definitions.hex_14.hex_73.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PolynomialDegreeExpansion
import Definitions.hex_3d.hex_89.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PolynomialTheoremCorollary
import Theorems.hex_1e.hex_41.Thm_Formalism_FourierDecayAlt_P_WordNormLpLemmas_p1cOfParts

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

namespace Formalism.FourierDecayAlt.P
theorem _root_.solution : Formalism.FourierDecayAlt.FormPairingAction.NormaliserBoundOfParts := Formalism.FourierDecayAlt.P.WordNormLpLemmas.p1cOfParts
end Formalism.FourierDecayAlt.P
