-- Prove2me | solution 1 for PI.FRS.coefAdd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T19:08:38.272513+00:00
-- url     : https://prove2.me/submissions/37ca1704-f64b-43d9-a5d5-3b6354d61474

import Mathlib
import Definitions.hex_9c.hex_22.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FlagScalarRelevance_DualExists
import Definitions.hex_38.hex_91.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FlagScalarRelevance_CoefXOfMem
import Theorems.hex_2c.hex_a0.Thm_P2M_PI_FRS_coefX_add__adac2393e2a6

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
theorem _root_.solution : CoefAdd := by
  intro E _ _ _ S r T F x y k hx hy
  exact coefX_add' F x y k hx hy
end PI.FRS
