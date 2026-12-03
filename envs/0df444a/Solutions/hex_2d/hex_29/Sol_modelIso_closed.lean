-- Prove2me | solution 1 for modelIso_closed
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T05:29:58.721005+00:00
-- url     : https://prove2.me/submissions/4b0d31aa-c20e-47b3-8b97-b3b6c4638f59

import Definitions.hex_2e.hex_74.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_WeylForU
import Definitions.hex_2f.hex_a1.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_ModelIso
import Definitions.hex_00.hex_69.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_PolyCoef
import Definitions.hex_ad.hex_fc.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_UnitaryDense
import Definitions.hex_6a.hex_d8.Def_Formalism_PeriodIntegrals_AdmissibleModel_WeylDim
import Definitions.hex_8a.hex_86.Def_Formalism_PeriodIntegrals_ExplicitFormulaCounts_WeylForU
import Theorems.hex_81.hex_c3.Thm_highest_weight_irreducible
import Theorems.hex_96.hex_fa.Thm_modelIso_of
import Theorems.hex_80.hex_b4.Thm_polynomial_coefficients
import Theorems.hex_26.hex_31.Thm_unitaryGroupDense_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem _root_.solution : PI.ModelIso := modelIso_of polynomial_coefficients unitaryGroupDense_holds highest_weight_irreducible
