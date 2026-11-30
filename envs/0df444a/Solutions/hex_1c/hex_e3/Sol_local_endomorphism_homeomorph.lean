-- Prove2me | solution 1 for local_endomorphism_homeomorph
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-25T16:03:55.543641+00:00
-- url     : https://prove2.me/submissions/7becfe93-5723-464e-b547-3c299d67360b

import Mathlib
import Definitions.hex_89.hex_04.Def_Formalism_PeriodIntegrals_LocalEnd
import Definitions.hex_2b.hex_34.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalEndomorphisms_Assembly
import Definitions.hex_23.hex_8b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalEndomorphisms_HenselRoot
import Definitions.hex_40.hex_b6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalEndomorphisms_IntVal
import Definitions.hex_32.hex_99.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_LocalEnd
import Theorems.hex_5f.hex_6f.Thm_PI_LocalEndW_henselRoot
import Theorems.hex_1d.hex_f8.Thm_PI_LocalEndW_intOfHensel
import Theorems.hex_d1.hex_66.Thm_PI_LocalEndW_localEndHomeo_of_three
import Theorems.hex_ee.hex_21.Thm_PI_LocalEndW_valOfInt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem _root_.solution : PI.LocalEndHomeo :=
  PI.LocalEndW.localEndHomeo_of_three PI.LocalEndW.henselRoot PI.LocalEndW.intOfHensel PI.LocalEndW.valOfInt
