-- Prove2me | solution 1 for hook_length_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T13:05:38.022549+00:00
-- url     : https://prove2.me/submissions/17fdc8d9-b5b5-4b15-b95c-a6b7287623e6

import Mathlib
import Definitions.hex_be.hex_16.Def_Formalism_PeriodIntegrals_HookBound
import Definitions.hex_c2.hex_a6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HookLengthBound_Assemble
import Definitions.hex_c0.hex_ce.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HookLengthBound_CapelliOps
import Definitions.hex_f7.hex_f9.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_HookBound
import Theorems.hex_9a.hex_b7.Thm_PI_HookSteps_Cap_capelli_determinant_identity
import Theorems.hex_39.hex_77.Thm_PI_HookSteps_hookBound_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem _root_.solution : PI.HookBound := PI.HookSteps.hookBound_of PI.HookSteps.Cap.capelli_determinant_identity
