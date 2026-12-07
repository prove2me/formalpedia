-- Prove2me | solution 2 for P2M_PI_UnitaryGroupMassFormula_UJClassMass_surjStep_of_herm__cff2303fdf32
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-07T20:46:43.907749+00:00
-- url     : https://prove2.me/submissions/424d4449-190c-4835-a873-80240a894027

import Definitions.hex_5f.hex_10.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnitaryClassMass_PPatchF
import Definitions.hex_1b.hex_1b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnitaryClassMass_PLatStep
import Definitions.hex_16.hex_79.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnitaryClassMass_UJClassMassOfOpen
import Definitions.hex_03.hex_8e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnitaryClassMass_UJClassMassOfHerm
import Theorems.hex_6b.hex_ea.Thm_PI_UnitaryGroupMassFormula_UJClassMass_lsOne
import Theorems.hex_a2.hex_13.Thm_PI_UnitaryGroupMassFormula_UJClassMass_surjStep_of_herm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.UJClassMass
namespace PI.UnitaryGroupMassFormula.UJClassMass
theorem _root_.solution (hH : HermApprox) : SurjStep := surjStep_of_herm hH lsOne
end PI.UnitaryGroupMassFormula.UJClassMass
