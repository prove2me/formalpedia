-- Prove2me | solution 1 for PI.FRS.coefLow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T12:10:05.376353+00:00
-- url     : https://prove2.me/submissions/e4e6ac7f-8f70-46ce-adb5-908b96e14c57

import Mathlib
import Definitions.hex_9c.hex_22.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FlagScalarRelevance_DualExists
import Definitions.hex_38.hex_91.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FlagScalarRelevance_CoefXOfMem
import Theorems.hex_53.hex_3f.Thm_P2M_PI_FRS_coefX_low__8e941bf1c23c

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.FRS
open NumberField Formalism.BasicNotions Formalism.MainNotions.S
namespace PI.FRS
theorem _root_.solution : CoefLow := by
  intro E _ _ _ S r T F a x k hx hk
  exact coefX_low' F a x k hx hk
end PI.FRS
