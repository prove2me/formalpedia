-- Prove2me | solution 1 for exp_triangle_inequality
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-25T16:02:52.214041+00:00
-- url     : https://prove2.me/submissions/a93ace19-167c-457c-b903-281485d54fdd

import Mathlib
import Definitions.hex_75.hex_4d.Def_Formalism_PeriodIntegrals_ExpTri
import Definitions.hex_47.hex_87.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ExponentialTriangular_ExpTriOfHorn
import Definitions.hex_9c.hex_3a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ExponentialTriangular_NormDetConjExp
import Definitions.hex_01.hex_59.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ExponentialTriangular_ProdLeOfInjective
import Definitions.hex_58.hex_e3.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_ExpTri
import Theorems.hex_1d.hex_8c.Thm_PI_ET_expTri_of_horn
import Theorems.hex_c2.hex_db.Thm_PI_ET_horn_of
import Theorems.hex_ea.hex_e9.Thm_PI_ET_kyFanDet


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem _root_.solution : PI.ExpTri := PI.ET.expTri_of_horn (PI.ET.horn_of PI.ET.kyFanDet)
