-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.le_weightedIntegrable_proof
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-25T16:41:29.307904+00:00
-- url     : https://prove2.me/submissions/525a8461-74ab-4341-9549-c65200d5d0ef

import Definitions.hex_cf.hex_73.Def_Formalism_HermitianCurvature_StatementLE
import Definitions.hex_8c.hex_69.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ShiftBound
import Definitions.hex_79.hex_70.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DegreeOfProdLinearLe
import Definitions.hex_70.hex_a4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_WeightedL2BoundedMul
import Definitions.hex_61.hex_ba.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_Cauchy
import Definitions.hex_dc.hex_4b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_Markov
import Definitions.hex_2b.hex_68.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DerivedCoefficientIntegrable
import Theorems.hex_ee.hex_33.Thm_Formalism_FourierDecayAlt_P_LEx2_derived_energy_L2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

namespace Formalism.FourierDecayAlt.P
theorem _root_.solution : Formalism.FourierDecayAlt.LE.WeightedIntegrable :=
  Formalism.FourierDecayAlt.P.LEx2.derived_energy_L2
end Formalism.FourierDecayAlt.P
