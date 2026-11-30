-- Prove2me | solution 1 for Formalism.L2.Th1.A.bridgeCurve
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-25T05:49:02.075293+00:00
-- url     : https://prove2.me/submissions/6ac86a34-6688-48ec-95d4-f91e6c958654

import Definitions.hex_56.hex_21.Def_Formalism_LocalToGlobal_TorsionIntegrality_WeierstrassTwoTorsion_CubeThreeR
import Definitions.hex_ab.hex_be.Def_Formalism_LocalToGlobal_TorsionIntegrality_WeierstrassTwoTorsion_WeierstrassSubstitution_TwoTorsionIntegral
import Definitions.hex_ec.hex_b9.Def_Formalism_LocalToGlobal_TorsionIntegrality_WeierstrassTwoTorsion_WeierstrassSubstitution_BridgeJ
import Definitions.hex_03.hex_62.Def_Formalism_LocalToGlobal_TorsionIntegrality_WeierstrassTwoTorsion_TwoTorsionU
import Theorems.hex_cf.hex_ab.Thm_Formalism_L2_Th1_A_wpInU
import Theorems.hex_7e.hex_bd.Thm_Formalism_L2_Th1_A_bridgeCurve_of
import Theorems.hex_f2.hex_58.Thm_Formalism_L2_Th1_A_coeffMem
import Theorems.hex_47.hex_dd.Thm_Formalism_L2_Th1_A_cubeTwoR


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
universe u v
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.A
namespace Formalism.L2.Th1.A
theorem _root_.solution : BridgeCurve := bridgeCurve_of coeffMem wpInU cubeTwoR
end Formalism.L2.Th1.A
