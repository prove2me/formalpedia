-- Prove2me | solution 1 for unimodular_local_standard
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T14:50:20.573269+00:00
-- url     : https://prove2.me/submissions/4515a6f1-b1c9-4659-8ce2-ec5ff0908ad0

import Mathlib
import Definitions.hex_bf.hex_e1.Def_Formalism_PeriodIntegrals_UnimodLocStd
import Definitions.hex_5d.hex_0f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnimodularLocalStandard_ExistsIsometryMemLocalizedAtSingle
import Definitions.hex_73.hex_bb.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnimodularLocalStandard_RepAll
import Definitions.hex_d0.hex_dc.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_UnimodLocStd
import Theorems.hex_72.hex_26.Thm_PI_UnitaryGroupMassFormula_UnimodLocStd_keyRep_of_ram
import Theorems.hex_9e.hex_84.Thm_PI_UnitaryGroupMassFormula_UnimodLocStd_keyStartRam_of_unit
import Theorems.hex_bf.hex_db.Thm_PI_UnitaryGroupMassFormula_UnimodLocStd_target_of_key
import Theorems.hex_3e.hex_bc.Thm_PI_UnitaryGroupMassFormula_UnimodLocStd_unitVecRam


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem _root_.solution : PI.UnimodLocStd :=
  PI.UnitaryGroupMassFormula.UnimodLocStd.target_of_key
    (PI.UnitaryGroupMassFormula.UnimodLocStd.keyRep_of_ram
      (PI.UnitaryGroupMassFormula.UnimodLocStd.keyStartRam_of_unit PI.UnitaryGroupMassFormula.UnimodLocStd.unitVecRam))
