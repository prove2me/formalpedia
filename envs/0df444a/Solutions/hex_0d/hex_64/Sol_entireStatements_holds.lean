-- Prove2me | solution 1 for entireStatements_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T05:34:40.259652+00:00
-- url     : https://prove2.me/submissions/9a7525df-d64d-4b63-9351-ea84c98e50a2

import Mathlib
import Definitions.hex_8a.hex_91.Def_Formalism_PeriodIntegrals_VacEntire
import Definitions.hex_21.hex_3e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_VacuumEntire_AnalyticAtHfLeft
import Definitions.hex_9a.hex_9b.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_VacEntire
import Theorems.hex_40.hex_0f.Thm_PI_VacEntire_UnitaryGroupMassFormula_iopEntire
import Theorems.hex_08.hex_a0.Thm_PI_VacEntire_UnitaryGroupMassFormula_tensEntire


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem _root_.solution : PI.VacEntire.Target :=
  ⟨PI.VacEntire.UnitaryGroupMassFormula.iopEntire, PI.VacEntire.UnitaryGroupMassFormula.tensEntire⟩
