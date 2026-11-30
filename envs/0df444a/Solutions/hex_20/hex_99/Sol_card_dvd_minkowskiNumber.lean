-- Prove2me | solution 1 for card_dvd_minkowskiNumber
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-25T10:28:58.378604+00:00
-- url     : https://prove2.me/submissions/0d0d67ec-bdfc-4917-8838-800f22c9d269

import Mathlib
import Definitions.hex_d4.hex_01.Def_Formalism_PeriodIntegrals_Minkowski
import Definitions.hex_40.hex_9e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MinkowskiBound_CharpolyDvdOfPowEqOne
import Definitions.hex_eb.hex_17.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MinkowskiBound_PowerSum
import Definitions.hex_8c.hex_09.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MinkowskiBound_MinkowskiBoundOfSteps
import Definitions.hex_4b.hex_9a.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_Minkowski
import Theorems.hex_79.hex_a2.Thm_PI_Mk_minkowskiBound_of_steps
import Theorems.hex_2c.hex_02.Thm_PI_Mk_powerSumStep
import Theorems.hex_12.hex_f9.Thm_PI_Mk_traceStep


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem _root_.solution : PI.MinkowskiBound :=
  PI.Mk.minkowskiBound_of_steps PI.Mk.traceStep PI.Mk.powerSumStep
