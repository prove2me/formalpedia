-- Prove2me | solution 1 for PI.HookSteps.hookBound_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T17:06:44.211908+00:00
-- url     : https://prove2.me/submissions/6cd274db-3aa9-44fd-8d6b-9e56dd69ef70

import Definitions.hex_79.hex_9f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HookLengthBound_HookBoundOfSteps
import Definitions.hex_f9.hex_a9.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HookLengthBound_ProdFactorialLe
import Definitions.hex_ea.hex_f1.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HookLengthBound_DeterminantAdjugate
import Definitions.hex_37.hex_48.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HookLengthBound_HighestWeightLastZero
import Definitions.hex_5a.hex_f4.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HookLengthBound_DetShift
import Definitions.hex_1f.hex_cd.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HookLengthBound_HookNorm
import Definitions.hex_c2.hex_a6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HookLengthBound_Assemble
import Theorems.hex_5f.hex_b0.Thm_PI_HookSteps_determinant_adjugate
import Theorems.hex_9a.hex_5e.Thm_PI_HookSteps_determinant_shift_norm
import Theorems.hex_35.hex_6d.Thm_PI_HookSteps_highest_weight_det_mul
import Theorems.hex_4c.hex_fa.Thm_PI_HookSteps_highest_weight_last_zero
import Theorems.hex_a8.hex_ec.Thm_PI_HookSteps_hookBound_of_steps
import Theorems.hex_62.hex_f3.Thm_PI_HookSteps_hook_bound
import Theorems.hex_f9.hex_a7.Thm_PI_HookSteps_hook_norm
import Theorems.hex_db.hex_63.Thm_PI_HookSteps_polynomial_eq_divisibility
import Theorems.hex_88.hex_b7.Thm_PI_HookSteps_rename_isomorphism


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PI PI.HookSteps
namespace PI.HookSteps
theorem _root_.solution (hD : DetDetId) : PI.HookBound :=
  hookBound_of_steps hook_bound hook_norm determinant_shift_norm rename_isomorphism
    highest_weight_det_mul highest_weight_last_zero determinant_adjugate hD polynomial_eq_divisibility
end PI.HookSteps
