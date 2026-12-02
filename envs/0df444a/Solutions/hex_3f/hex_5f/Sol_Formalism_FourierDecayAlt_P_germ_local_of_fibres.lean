-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.germ_local_of_fibres
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-02T18:24:26.004031+00:00
-- url     : https://prove2.me/submissions/81b7ed28-74c8-4c49-b3e5-0c1f7cfdc4fb

import Definitions.hex_5c.hex_99.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_GermLocalOfRealised
import Definitions.hex_37.hex_ea.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_GermLocalOfFibres
import Theorems.hex_a8.hex_dd.Thm_Formalism_FourierDecayAlt_P_GermRealisation_germLocOfFibres

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

namespace Formalism.FourierDecayAlt.P
theorem _root_.solution : Formalism.FourierDecayAlt.P.GermRealisation.GermLocOfFibres := Formalism.FourierDecayAlt.P.GermRealisation.germLocOfFibres
end Formalism.FourierDecayAlt.P
