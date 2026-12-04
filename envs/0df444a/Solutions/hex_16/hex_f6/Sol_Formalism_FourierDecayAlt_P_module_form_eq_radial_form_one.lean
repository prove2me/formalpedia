-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.module_form_eq_radial_form_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T21:24:18.971362+00:00
-- url     : https://prove2.me/submissions/1903fc61-899a-4adf-a3c2-d8302bc0e2fd

import Definitions.hex_4f.hex_54.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_IntegrableOfDecay4
import Definitions.hex_33.hex_a6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_StandardPairingDecay
import Definitions.hex_0e.hex_28.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_VectorVanishesBigCell
import Definitions.hex_df.hex_c9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BigCellInversePair
import Definitions.hex_5a.hex_96.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ModuleFormEqRadialFormOne
import Theorems.hex_7a.hex_0c.Thm_Formalism_FourierDecayAlt_P_PBF_formOne

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P
namespace Formalism.FourierDecayAlt.P
theorem _root_.solution : Formalism.FourierDecayAlt.P.PBO.FormOne := PBF.formOne
end Formalism.FourierDecayAlt.P
