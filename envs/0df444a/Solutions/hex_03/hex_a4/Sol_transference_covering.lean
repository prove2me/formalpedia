-- Prove2me | solution 1 for transference_covering
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-25T10:43:38.942135+00:00
-- url     : https://prove2.me/submissions/bc31ab02-bb38-4811-ae45-f58376768136

import Mathlib
import Definitions.hex_b9.hex_08.Def_Formalism_PeriodIntegrals_Transference
import Definitions.hex_da.hex_9d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeTransference_Skeleton
import Definitions.hex_93.hex_1b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeTransference_Poisson
import Definitions.hex_68.hex_e3.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeTransference_NumericMain
import Definitions.hex_ea.hex_33.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeTransference_KeySmall
import Definitions.hex_6d.hex_9c.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_TransferenceCover
import Theorems.hex_2e.hex_dd.Thm_P2M_PI_Tr_transferenceCover_of__d6bd68747b26
import Theorems.hex_ce.hex_51.Thm_PI_Tr_gaussStep
import Theorems.hex_45.hex_1c.Thm_PI_Tr_keySmall
import Theorems.hex_4b.hex_18.Thm_PI_Tr_poissonGauss


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem _root_.solution : PI.TransferenceCover :=
  PI.Tr.transferenceCover_of' PI.Tr.poissonGauss PI.Tr.gaussStep PI.Tr.keySmall
