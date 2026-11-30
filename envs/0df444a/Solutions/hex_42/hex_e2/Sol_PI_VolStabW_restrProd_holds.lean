-- Prove2me | solution 1 for PI.VolStabW.restrProd_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-25T12:50:59.926477+00:00
-- url     : https://prove2.me/submissions/1722baa9-e0c0-4eb1-ae38-61136c8c8797

import Mathlib
import Definitions.hex_34.hex_e5.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeilStabilizerVolume_RestrProdSt
import Definitions.hex_45.hex_ae.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeilStabilizerVolume_RestrProdA
import Definitions.hex_a6.hex_8c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeilStabilizerVolume_RestrProdG
import Definitions.hex_b8.hex_22.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeilStabilizerVolume_FiniteOnCompacts
import Definitions.hex_57.hex_33.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeilStabilizerVolume_RPGlue
import Definitions.hex_85.hex_e1.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeilStabilizerVolume_RpAbsHolds
import Definitions.hex_0e.hex_c9.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeilStabilizerVolume_RestrProdAlt
import Theorems.hex_e7.hex_85.Thm_PI_VolStabW_RestrProdA_latCofin_holds
import Theorems.hex_29.hex_e1.Thm_PI_VolStabW_RestrProdA_rpTail_holds
import Theorems.hex_c8.hex_bd.Thm_PI_VolStabW_RestrProdG_rpGram_holds
import Theorems.hex_6d.hex_4c.Thm_PI_VolStabW_restrProd_of
import Theorems.hex_7f.hex_4e.Thm_PI_VolStabW_rpAbs_holds
import Theorems.hex_37.hex_8e.Thm_PI_VolStabW_rpFib_holds
import Theorems.hex_7a.hex_d9.Thm_PI_VolStabW_rpGlue_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PI PI.VolStabW
namespace PI.VolStabW
theorem _root_.solution : RestrProd :=
  restrProd_of rpAbs_holds rpFib_holds rpGlue_holds RestrProdG.rpGram_holds
    RestrProdA.rpTail_holds RestrProdA.latCofin_holds
end PI.VolStabW
