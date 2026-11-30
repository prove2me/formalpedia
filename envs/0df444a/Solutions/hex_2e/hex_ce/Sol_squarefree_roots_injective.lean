-- Prove2me | solution 1 for squarefree_roots_injective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-25T16:20:35.928448+00:00
-- url     : https://prove2.me/submissions/7b1ecc43-f11e-4633-8e3c-8784f0632ea2

import Mathlib
import Definitions.hex_22.hex_d5.Def_Formalism_PeriodIntegrals_SqfRootsInj
import Definitions.hex_17.hex_7d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SquarefreeRootsInjective_WitMain
import Definitions.hex_d7.hex_a6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SquarefreeRootsInjective_RpowQuarterPowFour
import Definitions.hex_18.hex_28.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_SqfRootsInj
import Theorems.hex_a0.hex_9e.Thm_PI_SqfRootsInj_W_claim_of
import Theorems.hex_6a.hex_ac.Thm_PI_SqfRootsInj_W_counted_labels_have_witness
import Theorems.hex_8f.hex_71.Thm_PI_SqfRootsInj_W_local_orbit_count


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem _root_.solution : PI.SqfRootsInj.Claim :=
  PI.SqfRootsInj.W.claim_of PI.SqfRootsInj.W.counted_labels_have_witness PI.SqfRootsInj.W.local_orbit_count
