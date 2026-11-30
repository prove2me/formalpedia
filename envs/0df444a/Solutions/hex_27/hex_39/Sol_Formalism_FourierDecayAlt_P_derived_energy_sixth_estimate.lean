-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.derived_energy_sixth_estimate
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-25T16:41:55.135914+00:00
-- url     : https://prove2.me/submissions/5341b2da-b307-4f70-9c20-a1bf0fadddf1

import Definitions.hex_cf.hex_73.Def_Formalism_HermitianCurvature_StatementLE
import Definitions.hex_8c.hex_69.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ShiftBound
import Definitions.hex_79.hex_70.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DegreeOfProdLinearLe
import Definitions.hex_70.hex_a4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_WeightedL2BoundedMul
import Definitions.hex_61.hex_ba.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_Cauchy
import Definitions.hex_dc.hex_4b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_Markov
import Definitions.hex_2b.hex_68.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DerivedCoefficientIntegrable
import Theorems.hex_41.hex_67.Thm_Formalism_FourierDecayAlt_P_LEx2_epStep6


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

namespace Formalism.FourierDecayAlt.P
theorem _root_.solution : Formalism.FourierDecayAlt.LE.EpStep6 :=
  Formalism.FourierDecayAlt.P.LEx2.epStep6
end Formalism.FourierDecayAlt.P
