-- Prove2me | solution 1 for Formalism.L2.DIV.C.hostIntFree
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T18:03:09.412229+00:00
-- url     : https://prove2.me/submissions/fab71c28-8138-4e50-b5d4-f266cad00099

import Definitions.hex_31.hex_e4.Def_Formalism_LocalToGlobal_Divisibility_Numbers
import Definitions.hex_93.hex_b8.Def_Formalism_LocalToGlobal_Divisibility_JetBounds_JetCounting_JetCountingProofs_SerAlongComp
import Definitions.hex_84.hex_7e.Def_Formalism_LocalToGlobal_Divisibility_JetBounds_JetCounting_JetCountingProofs_IntegralCombinationHolds
import Definitions.hex_19.hex_b1.Def_Formalism_LocalToGlobal_Divisibility_JetBounds_JetCounting_IntegralSeriesOneLetter
import Theorems.hex_c9.hex_23.Thm_Formalism_L2_DIV_C_integralFree_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.L2 Formalism.L2.DIV Formalism.L2.DIV.C
namespace Formalism.L2.DIV.C
theorem _root_.solution : HostIntFree := integralFree_holds
end Formalism.L2.DIV.C
