-- Prove2me | solution 1 for PI.weil_quotient_measure
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-25T11:41:41.69017+00:00
-- url     : https://prove2.me/submissions/61acb564-f67e-4a4e-bb87-142dda62bf5b

import Mathlib
import Definitions.hex_fe.hex_2c.Def_Formalism_PeriodIntegrals_WeilQuotMeas
import Definitions.hex_a3.hex_30.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeilQuotientMeasure_StepBruhat
import Definitions.hex_b5.hex_61.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeilQuotientMeasure_InvInv
import Definitions.hex_cc.hex_38.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeilQuotientMeasure_LintegralMulAvgComm
import Definitions.hex_c3.hex_b6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeilQuotientMeasure_Bruhat
import Definitions.hex_85.hex_39.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_QuotMeasUniq
import Definitions.hex_4d.hex_a4.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_WeilQuotMeas
import Theorems.hex_da.hex_7b.Thm_PI_WeilQuotMeas_UnitaryGroupMassFormula_stepBruhat
import Theorems.hex_44.hex_86.Thm_PI_WeilQuotMeas_UnitaryGroupMassFormula_stepInvInv
import Theorems.hex_da.hex_cb.Thm_PI_WeilQuotMeas_UnitaryGroupMassFormula_weilQuotient_of_parts
import Theorems.hex_da.hex_8b.Thm_PI_wqUnique


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PI
namespace PI
theorem _root_.solution : PI.WeilQuotMeas.WeilQuotient :=
  PI.WeilQuotMeas.UnitaryGroupMassFormula.weilQuotient_of_parts PI.WeilQuotMeas.UnitaryGroupMassFormula.stepBruhat
    PI.WeilQuotMeas.UnitaryGroupMassFormula.stepInvInv PI.wqUnique
end PI
