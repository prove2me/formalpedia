-- Prove2me | solution 1 for PI.VolStabS.exStab_of_nu
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T14:04:07.330611+00:00
-- url     : https://prove2.me/submissions/aa289681-194e-4f43-8349-233c4d39f9b8

import Mathlib
import Definitions.hex_36.hex_44.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_ExStabFin
import Definitions.hex_e4.hex_3d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_OrbTupFin
import Definitions.hex_95.hex_28.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_ExStabOrb
import Theorems.hex_48.hex_0f.Thm_PI_VolStabS_exStab_of_orb
import Theorems.hex_94.hex_3d.Thm_PI_VolStabS_orbTup_holds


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
theorem _root_.solution (hI : NuInv) (hF : NuFin) (hN : NuNeZero) : ExStab :=
  exStab_of_orb orbTup_holds hI hF hN
end PI.VolStabS
