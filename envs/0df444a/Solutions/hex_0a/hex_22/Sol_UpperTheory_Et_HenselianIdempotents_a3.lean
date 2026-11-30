-- Prove2me | solution 1 for UpperTheory.Et.HenselianIdempotents.a3
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T20:59:19.103419+00:00
-- url     : https://prove2.me/submissions/da3193c5-8e4b-44c8-a6bc-072dd01b6b8d

import Mathlib
import Definitions.hex_c6.hex_0b.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_LiftIdempotentFactorizationHolds
import Definitions.hex_bf.hex_82.Def_Development_EtaleCohomology_EtaleSheaves_FiniteChartSurjPf
import Definitions.hex_da.hex_76.Def_Development_EtaleCohomology_EtaleSheaves_HensIdemCut
import Definitions.hex_96.hex_6a.Def_Development_EtaleCohomology_EtaleSheaves_LChartPf
import Definitions.hex_bd.hex_28.Def_Development_EtaleCohomology_EtaleSheaves_LEtaleLiftPf
import Definitions.hex_1e.hex_d3.Def_Development_EtaleCohomology_EtaleSheaves_LFactorPf
import Definitions.hex_30.hex_50.Def_Development_EtaleCohomology_EtaleSheaves_LIdemLiftPf
import Definitions.hex_67.hex_67.Def_Development_EtaleCohomology_EtaleSheaves_LIdemPf
import Definitions.hex_8c.hex_51.Def_Development_EtaleCohomology_EtaleSheaves_LJacPf
import Definitions.hex_d4.hex_8a.Def_Development_EtaleCohomology_EtaleSheaves_LMonicPf
import Definitions.hex_02.hex_e7.Def_Development_EtaleCohomology_EtaleSheaves_SurjectiveCharts_EtaleSurjectiveChartOfFiniteChartSurj
import Definitions.hex_68.hex_2d.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_EtaleCohomology_EtaleAxioms_HenselianIdempotents
import Theorems.hex_38.hex_1a.Thm_UpperTheory_Et_HenselianIdempotents_a2
import Theorems.hex_56.hex_89.Thm_LateralTheory_E_LIdemLiftPf_LIdemLift_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperTheory UpperTheory.Et UpperTheory.Et.HenselianIdempotents
namespace UpperTheory.Et.HenselianIdempotents
theorem _root_.solution : LateralTheory.E.LChartPf.LIdemLift := LateralTheory.E.LIdemLiftPf.LIdemLift_of a2
end UpperTheory.Et.HenselianIdempotents
