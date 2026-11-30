-- Prove2me | solution 1 for PI.VolStabSW.exStab_of_nu
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T13:12:52.106198+00:00
-- url     : https://prove2.me/submissions/7cac892e-7995-4b5a-8885-93374e1b2bc8

import Mathlib
import Definitions.hex_a1.hex_75.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerOrbitVolume_ExStabFin
import Definitions.hex_4c.hex_e9.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerOrbitVolume_OrbTupFin
import Definitions.hex_21.hex_f7.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerOrbitVolume_ExStabOrb
import Theorems.hex_7e.hex_e5.Thm_PI_VolStabSW_exStab_of_orb
import Theorems.hex_0b.hex_6e.Thm_PI_VolStabSW_orbTup_holds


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
theorem _root_.solution (hI : NuInv) (hF : NuFin) (hN : NuNeZero) : ExStab :=
  exStab_of_orb orbTup_holds hI hF hN
end PI.VolStabSW
