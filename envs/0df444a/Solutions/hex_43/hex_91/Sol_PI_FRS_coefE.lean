-- Prove2me | solution 1 for PI.FRS.coefE
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T00:00:32.182567+00:00
-- url     : https://prove2.me/submissions/fe5285f7-9677-4f69-bc08-283d74dbc086

import Mathlib
import Definitions.hex_9c.hex_22.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FlagScalarRelevance_DualExists
import Definitions.hex_38.hex_91.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FlagScalarRelevance_CoefXOfMem
import Theorems.hex_bb.hex_2d.Thm_P2M_PI_FRS_coefX_e__7246126accd0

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
theorem _root_.solution : CoefE := by
  intro E _ _ _ S r T F j k
  exact coefX_e' F j k
end PI.FRS
