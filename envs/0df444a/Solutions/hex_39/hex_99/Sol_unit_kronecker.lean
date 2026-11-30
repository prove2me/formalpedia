-- Prove2me | solution 1 for unit_kronecker
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-25T16:04:15.877232+00:00
-- url     : https://prove2.me/submissions/073b4103-2ccd-44a1-a819-139e9133112d

import Mathlib
import Definitions.hex_85.hex_9d.Def_Formalism_PeriodIntegrals_UnitKron
import Definitions.hex_7a.hex_a6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnitKronecker_Development
import Definitions.hex_76.hex_5a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnitKronecker_PosDefFormNeZero
import Definitions.hex_61.hex_6d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnitKronecker_EqZeroOfMulVec
import Definitions.hex_62.hex_20.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnitKronecker_IntRootProp
import Definitions.hex_0a.hex_bc.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_UnitKron
import Theorems.hex_f9.hex_3b.Thm_PI_UnitKronW_stepA
import Theorems.hex_e5.hex_ca.Thm_PI_UnitKronW_stepB
import Theorems.hex_80.hex_8f.Thm_PI_UnitKronW_stepC
import Theorems.hex_ae.hex_6b.Thm_PI_UnitKronW_unitKron_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem _root_.solution : PI.UnitKron :=
  PI.UnitKronW.unitKron_of PI.UnitKronW.stepA PI.UnitKronW.stepB PI.UnitKronW.stepC
