-- Prove2me | solution 1 for length_pole_t0
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T11:29:37.297484+00:00
-- url     : https://prove2.me/submissions/f7b53c18-1b80-4f9b-a186-f87fe92ae8e9

import Definitions.hex_a2.hex_83.Def_Formalism_PeriodIntegrals_LengthPoleInLift
import Definitions.hex_81.hex_f4.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PoleLengthBound_PoleLengthBound
import Definitions.hex_bd.hex_88.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_LengthPoleInLift
import Theorems.hex_f0.hex_00.Thm_PI_PoleLengthCount_pole_length_bound


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem _root_.solution : PI.LengthPoleInLift := PI.PoleLengthCount.pole_length_bound
