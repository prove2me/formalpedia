-- Prove2me | solution 1 for PI.PC.loop_run
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T12:20:08.43397+00:00
-- url     : https://prove2.me/submissions/7393a2f6-a0ee-4753-912b-fbc1a17bb9ec

import Mathlib
import Definitions.hex_61.hex_1e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ChebyshevPrimeBounds_SmallLoop

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PI PI.PC
namespace PI.PC
theorem _root_.solution : loop 362 131070 2 0 1 = true := by decide +kernel
end PI.PC
