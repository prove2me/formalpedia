-- Prove2me | solution 1 for UpperTheory.V.Z.Tf.Orb.orbLin_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T17:56:41.8783+00:00
-- url     : https://prove2.me/submissions/e6bdee43-19c4-4736-bebf-e82ada3973b8

import Definitions.hex_bf.hex_3e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_TraceFormula_OrbitalIntegrals_QuotFubiniOf
import Definitions.hex_29.hex_8c.Def_Development_AutomorphicArithmetic_Foundations_Convolution_TwistedLocalOrbits_OrbProper
import Definitions.hex_fe.hex_a1.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_TraceFormula_OrbitalIntegrals_QuotFubiniHolds
import Theorems.hex_d3.hex_6c.Thm_UpperTheory_V_Z_Tf_Orb_orbProper_holds
import Theorems.hex_d6.hex_cc.Thm_UpperTheory_V_Z_Tf_Orb_orbLin_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperTheory UpperTheory.V UpperTheory.V.Z UpperTheory.V.Z.Tf UpperTheory.V.Z.Tf.Orb
namespace UpperTheory.V.Z.Tf.Orb
theorem _root_.solution : OrbLin := orbLin_of orbProper_holds
end UpperTheory.V.Z.Tf.Orb
