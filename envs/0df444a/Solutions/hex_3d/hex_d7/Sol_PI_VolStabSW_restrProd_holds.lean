-- Prove2me | solution 1 for PI.VolStabSW.restrProd_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T09:43:05.708779+00:00
-- url     : https://prove2.me/submissions/3a0f224b-acaf-4f0a-9283-9d64f6cc6eee

import Mathlib
import Definitions.hex_76.hex_fa.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerOrbitVolume_RestrProdSt
import Definitions.hex_14.hex_b0.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerOrbitVolume_RestrProdA
import Definitions.hex_48.hex_e4.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerOrbitVolume_RestrProdG
import Definitions.hex_7e.hex_15.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerOrbitVolume_FiniteOnCompacts
import Definitions.hex_bd.hex_1b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerOrbitVolume_RPGlue
import Definitions.hex_a0.hex_08.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerOrbitVolume_RpAbsHolds
import Definitions.hex_8c.hex_6c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerOrbitVolume_RestrProdAlt
import Theorems.hex_f9.hex_fd.Thm_PI_VolStabSW_RestrProdA_latCofin_holds
import Theorems.hex_47.hex_b1.Thm_PI_VolStabSW_RestrProdA_rpTail_holds
import Theorems.hex_a7.hex_5f.Thm_PI_VolStabSW_RestrProdG_rpGram_holds
import Theorems.hex_63.hex_09.Thm_PI_VolStabSW_restrProd_of
import Theorems.hex_5a.hex_35.Thm_PI_VolStabSW_rpAbs_holds
import Theorems.hex_eb.hex_a3.Thm_PI_VolStabSW_rpFib_holds
import Theorems.hex_d9.hex_b6.Thm_PI_VolStabSW_rpGlue_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PI PI.VolStabSW
namespace PI.VolStabSW
theorem _root_.solution : RestrProd :=
  restrProd_of rpAbs_holds rpFib_holds rpGlue_holds RestrProdG.rpGram_holds
    RestrProdA.rpTail_holds RestrProdA.latCofin_holds
end PI.VolStabSW
