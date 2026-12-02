-- Prove2me | solution 2 for PI.VolStabSW.volAA_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T18:06:02.458164+00:00
-- url     : https://prove2.me/submissions/8509a692-2ed1-4bf5-a7e9-86d201f10ce3

import Mathlib
import Definitions.hex_54.hex_c0.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerOrbitVolume_LocDensVolTop
import Definitions.hex_cf.hex_7a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerOrbitVolume_LocDensChLift
import Definitions.hex_48.hex_2b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerOrbitVolume_LocDensVolDone
import Theorems.hex_ab.hex_ec.Thm_PI_VolStabSW_chLift_holds
import Theorems.hex_8c.hex_f3.Thm_PI_VolStabSW_volAA_of_lift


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
theorem _root_.solution : VolAA := volAA_of_lift chLift_holds
end PI.VolStabSW
