-- Prove2me | solution 1 for Formalism.L2.SG.TermOp.Vanish.rational_cocompact_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T22:39:19.947558+00:00
-- url     : https://prove2.me/submissions/561b470d-8954-42ba-95b3-25790dba97e0

import Definitions.hex_22.hex_a4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_RCocompactPfMain
import Definitions.hex_7a.hex_ba.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_RCocompactPfApproxFinal
import Definitions.hex_77.hex_50.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_RCocompactPfMem
import Definitions.hex_c7.hex_b4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_RCocompactPfFinal
import Theorems.hex_64.hex_68.Thm_Formalism_L2_SG_TermOp_Vanish_rCocompactC_of
import Theorems.hex_2c.hex_e1.Thm_Formalism_L2_SG_TermOp_Vanish_ratApprox_holds
import Theorems.hex_e1.hex_82.Thm_Formalism_L2_SG_TermOp_Vanish_ratMem_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.TermOp Formalism.L2.SG.TermOp.Vanish
namespace Formalism.L2.SG.TermOp.Vanish
theorem _root_.solution : RCocompactC := rCocompactC_of ratApprox_holds ratMem_holds
end Formalism.L2.SG.TermOp.Vanish
