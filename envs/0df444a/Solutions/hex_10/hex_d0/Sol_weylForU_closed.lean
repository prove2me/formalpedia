-- Prove2me | solution 1 for weylForU_closed
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T09:47:24.942419+00:00
-- url     : https://prove2.me/submissions/dfc8efc2-f97d-43c2-be37-719e56fbd1db

import Definitions.hex_2e.hex_74.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_WeylForU
import Definitions.hex_2f.hex_a1.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_ModelIso
import Definitions.hex_00.hex_69.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_PolyCoef
import Definitions.hex_ad.hex_fc.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_UnitaryDense
import Definitions.hex_6a.hex_d8.Def_Formalism_PeriodIntegrals_AdmissibleModel_WeylDim
import Definitions.hex_8a.hex_86.Def_Formalism_PeriodIntegrals_ExplicitFormulaCounts_WeylForU
import Theorems.hex_b7.hex_99.Thm_nablaDim_closed
import Theorems.hex_2d.hex_29.Thm_modelIso_closed
import Theorems.hex_15.hex_66.Thm_PI_WeylForUWork_weylForU_of
import Theorems.hex_4b.hex_e8.Thm_weylForU_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem _root_.solution : PI.WeylForU := weylForU_of modelIso_closed nablaDim_closed
