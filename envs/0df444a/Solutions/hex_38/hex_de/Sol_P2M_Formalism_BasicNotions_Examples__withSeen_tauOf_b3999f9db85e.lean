-- Prove2me | solution 1 for P2M_Formalism_BasicNotions_Examples__withSeen_tauOf_b3999f9db85e
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T02:22:44.07556+00:00
-- url     : https://prove2.me/submissions/855dce0b-95ab-4b6f-9c83-15fff62f1fc6

import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_91.hex_d4.Def_Formalism_LocalRingCardinality_SpanPowerMembership_WithSeenTauOf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Examples₂
namespace Formalism.BasicNotions.Examples₂
theorem _root_.solution (D : D7) (seen tau u) : ((withSeen D seen tau).fm u).tauOf = tau u := rfl
end Formalism.BasicNotions.Examples₂
