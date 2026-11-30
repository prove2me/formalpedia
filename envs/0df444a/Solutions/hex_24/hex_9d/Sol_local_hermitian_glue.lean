-- Prove2me | solution 1 for local_hermitian_glue
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T15:15:23.818277+00:00
-- url     : https://prove2.me/submissions/a232db13-a2ce-49b1-b494-7312e0df9094

import Definitions.hex_9d.hex_49.Def_Formalism_PeriodIntegrals_LocHerm
import Definitions.hex_76.hex_d2.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalGluing_LocGlueOf
import Definitions.hex_69.hex_1b.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_LocOProj
import Definitions.hex_66.hex_d2.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_LocGlue
import Theorems.hex_4a.hex_23.Thm_PI_LocHerm_Glue_locGlue_of
import Theorems.hex_94.hex_5b.Thm_projectiveOverOrder


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem _root_.solution : PI.LocHerm.LocGlue :=
  PI.LocHerm.Glue.locGlue_of projectiveOverOrder
