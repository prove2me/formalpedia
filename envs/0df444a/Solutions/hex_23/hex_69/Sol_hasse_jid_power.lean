-- Prove2me | solution 1 for hasse_jid_power
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T13:14:10.335676+00:00
-- url     : https://prove2.me/submissions/a8a15e00-b30d-4383-9eb5-096e9eb78fe5

import Definitions.hex_c8.hex_f8.Def_Formalism_PeriodIntegrals_HasseJidPow
import Definitions.hex_cd.hex_c3.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HasseJacobsonPowers_SfrMulMemJHfr
import Definitions.hex_6f.hex_b8.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_HassePresH
import Definitions.hex_9d.hex_6b.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_HasseJidPow
import Theorems.hex_fc.hex_26.Thm_PI_HJP_hasseJidPow_of
import Theorems.hex_66.hex_a9.Thm_hasse_presentation


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem _root_.solution : PI.HasseJidPow := PI.HJP.hasseJidPow_of hasse_presentation
