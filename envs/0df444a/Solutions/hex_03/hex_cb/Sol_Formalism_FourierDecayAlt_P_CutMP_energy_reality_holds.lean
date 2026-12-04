-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.energy_reality_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T01:54:29.544495+00:00
-- url     : https://prove2.me/submissions/8b148bc1-8ea7-4860-8851-fed62ffede2d

import Definitions.hex_5b.hex_18.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutMP2
import Definitions.hex_d9.hex_44.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutERAsm
import Definitions.hex_1f.hex_cf.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutERCapAdjAsm
import Definitions.hex_28.hex_c4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutERCapAdjS
import Definitions.hex_60.hex_4f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutEnergyReal
import Theorems.hex_7c.hex_75.Thm_Formalism_FourierDecayAlt_P_CutMP_ER_capAdjInt_of_scalar
import Theorems.hex_ee.hex_a6.Thm_Formalism_FourierDecayAlt_P_CutMP_ER_capacity_adjoint_scalar
import Theorems.hex_b5.hex_f7.Thm_Formalism_FourierDecayAlt_P_CutMP_ER_energyReal_of_capAdjInt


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
theorem _root_.solution : EnergyReal :=
  ER.energyReal_of_capAdjInt (ER.capAdjInt_of_scalar ER.capacity_adjoint_scalar)
end Formalism.FourierDecayAlt.P.CutMP
