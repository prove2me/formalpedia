-- Prove2me | solution 1 for PI.VolStabSW.densAA_of_open
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T19:02:28.007131+00:00
-- url     : https://prove2.me/submissions/bc0d3f8d-238d-4f8f-875b-23d818573d97

import Mathlib
import Definitions.hex_d8.hex_bc.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerOrbitVolume_LocDensHIL
import Definitions.hex_0c.hex_fe.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerOrbitVolume_LocDensHF
import Definitions.hex_1e.hex_ac.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerOrbitVolume_LocDensFFAll
import Definitions.hex_e2.hex_85.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerOrbitVolume_LocDensHH
import Definitions.hex_99.hex_be.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerOrbitVolume_LocDensVol
import Definitions.hex_81.hex_f8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerOrbitVolume_LocDensHTop
import Theorems.hex_09.hex_53.Thm_PI_VolStabSW_densAA_of
import Theorems.hex_ca.hex_9d.Thm_PI_VolStabSW_fFCount_holds
import Theorems.hex_aa.hex_78.Thm_PI_VolStabSW_fibLat_holds
import Theorems.hex_78.hex_51.Thm_PI_VolStabSW_idxAA_of
import Theorems.hex_99.hex_04.Thm_PI_VolStabSW_idxL_holds
import Theorems.hex_4b.hex_be.Thm_PI_VolStabSW_latFacts_holds
import Theorems.hex_eb.hex_20.Thm_PI_VolStabSW_resAA_of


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
theorem _root_.solution (hV : VolAA) (hH : HensAA) (hI : IdxH) (hC : CntAA) : DensAA :=
  densAA_of fibLat_holds fFCount_holds
    (resAA_of hV latFacts_holds hH (idxAA_of idxL_holds hI) hC)
end PI.VolStabSW
