-- Prove2me | solution 1 for Formalism.L2.Th1.A.shortInv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-25T02:49:45.444423+00:00
-- url     : https://prove2.me/submissions/a9a6212c-43f7-409f-b813-b75f0441a97e

import Definitions.hex_c5.hex_90.Def_Formalism_LocalToGlobal_TorsionIntegrality_WeierstrassTwoTorsion_FglInvariant
import Definitions.hex_9e.hex_52.Def_Formalism_LocalToGlobal_TorsionIntegrality_WeierstrassTwoTorsion_WeierstrassSubstitution_FormalGroupConstCoeffZero
import Definitions.hex_f2.hex_17.Def_Formalism_LocalToGlobal_TorsionIntegrality_WeierstrassTwoTorsion_WeierstrassSubstitution_BridgeK
import Definitions.hex_56.hex_21.Def_Formalism_LocalToGlobal_TorsionIntegrality_WeierstrassTwoTorsion_CubeThreeR
import Theorems.hex_3a.hex_4e.Thm_Formalism_L2_Th1_A_short_weierstrass_inverse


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
theorem _root_.solution : ShortInv := short_weierstrass_inverse
end Formalism.L2.Th1.A
