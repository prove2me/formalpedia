-- Prove2me | solution 1 for PI.OrbRestr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T13:04:32.753547+00:00
-- url     : https://prove2.me/submissions/abbd8be8-071f-4ecc-bb64-59a25ccc2867

import Definitions.hex_e7.hex_53.Def_Formalism_PeriodIntegrals_OrbRestr
import Definitions.hex_60.hex_fa.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OrbitJetRestriction_OrbitRestriction
import Definitions.hex_1c.hex_28.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_OrbRestr
import Theorems.hex_16.hex_ec.Thm_PI_OrbJet_OrbW_orbitRestriction


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

namespace PI
theorem _root_.solution : ∀ (D : Formalism.BasicNotions.D7) (E : PI.OrbJet.Ent D), PI.OrbJet.OrbitRestriction E :=
  PI.OrbJet.OrbW.orbitRestriction
end PI
