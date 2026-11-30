-- Prove2me | solution 1 for PI.VolStabS.restrProd_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T14:01:44.749147+00:00
-- url     : https://prove2.me/submissions/6d02f46e-257e-4652-948f-f960de78ac87

import Mathlib
import Definitions.hex_40.hex_85.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_RestrProdSt
import Definitions.hex_10.hex_b4.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_RestrProdA
import Definitions.hex_64.hex_30.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_RestrProdG
import Definitions.hex_96.hex_14.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_FiniteOnCompacts
import Definitions.hex_84.hex_c1.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_RPGlue
import Definitions.hex_d2.hex_2c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_RpAbsHolds
import Definitions.hex_fc.hex_cc.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_RestrProdAlt
import Theorems.hex_d1.hex_de.Thm_PI_VolStabS_RestrProdA_latCofin_holds
import Theorems.hex_10.hex_96.Thm_PI_VolStabS_RestrProdA_rpTail_holds
import Theorems.hex_af.hex_8f.Thm_PI_VolStabS_RestrProdG_rpGram_holds
import Theorems.hex_33.hex_12.Thm_PI_VolStabS_restrProd_of
import Theorems.hex_aa.hex_63.Thm_PI_VolStabS_rpAbs_holds
import Theorems.hex_3e.hex_51.Thm_PI_VolStabS_rpFib_holds
import Theorems.hex_bf.hex_66.Thm_PI_VolStabS_rpGlue_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PI PI.VolStabS
namespace PI.VolStabS
theorem _root_.solution : RestrProd :=
  restrProd_of rpAbs_holds rpFib_holds rpGlue_holds RestrProdG.rpGram_holds
    RestrProdA.rpTail_holds RestrProdA.latCofin_holds
end PI.VolStabS
