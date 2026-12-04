-- Prove2me | solution 1 for Formalism.L2.SG.TermOp.Vanish.ratApprox_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T15:19:39.243435+00:00
-- url     : https://prove2.me/submissions/516962d4-52cc-4243-89b0-ab6e4f0010cb

import Definitions.hex_8a.hex_09.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_RCocompactPfSolApprox
import Definitions.hex_7a.hex_ba.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_RCocompactPfApproxFinal
import Theorems.hex_b3.hex_f2.Thm_Formalism_L2_SG_TermOp_Vanish_ratApprox_of_sol
import Theorems.hex_5a.hex_84.Thm_Formalism_L2_SG_TermOp_Vanish_ratSolApprox_holds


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
theorem _root_.solution : RatApprox := ratApprox_of_sol ratSolApprox_holds
end Formalism.L2.SG.TermOp.Vanish
