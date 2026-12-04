-- Prove2me | solution 1 for gTLower_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T22:33:12.538911+00:00
-- url     : https://prove2.me/submissions/2529d52a-67ea-4e10-a42b-91f7f0fbb399

import Definitions.hex_1a.hex_c8.Def_Formalism_PeriodIntegrals_GTLower
import Definitions.hex_5e.hex_b2.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_HwIrred
import Definitions.hex_b7.hex_a9.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_GTBranch
import Definitions.hex_72.hex_db.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_SchurFock
import Definitions.hex_2d.hex_a6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GelfandTsetlinLowering_GTLowerOf
import Definitions.hex_7a.hex_30.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_GTLower
import Theorems.hex_75.hex_5a.Thm_PI_WGL_gTLower_of
import Theorems.hex_55.hex_20.Thm_gelfand_tsetlin_branching
import Theorems.hex_81.hex_c3.Thm_highest_weight_irreducible
import Theorems.hex_9d.hex_29.Thm_schur_fock


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem _root_.solution (h2 : Formalism.BasicNotions.FactDelDualNabla) : PI.GTLower :=
  PI.WGL.gTLower_of h2 highest_weight_irreducible gelfand_tsetlin_branching schur_fock
