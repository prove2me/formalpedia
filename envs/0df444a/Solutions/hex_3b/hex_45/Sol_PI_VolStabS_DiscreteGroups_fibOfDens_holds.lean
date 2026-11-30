-- Prove2me | solution 1 for PI.VolStabS.DiscreteGroups.fibOfDens_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T13:45:30.019946+00:00
-- url     : https://prove2.me/submissions/d6b2322c-513d-4deb-9ade-4c915300bc36

import Mathlib
import Definitions.hex_84.hex_69.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_FibGlue
import Definitions.hex_d9.hex_c3.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_FibDis
import Theorems.hex_73.hex_4b.Thm_PI_VolStabS_DiscreteGroups_disintStep_holds
import Theorems.hex_d3.hex_d8.Thm_PI_VolStabS_Glue_fibOfDens_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.VolStabS PI.VolStabS.DiscreteGroups
open MeasureTheory Topology Set Filter PI.VolStabS PI.VolStabS.Glue
open scoped ENNReal
namespace PI.VolStabS.DiscreteGroups
theorem _root_.solution : FibOfDens := fibOfDens_of disintStep_holds
end PI.VolStabS.DiscreteGroups
