-- Prove2me | solution 1 for PI.SSE.sigmaStarEx
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T12:21:39.745141+00:00
-- url     : https://prove2.me/submissions/ee1466cb-5ac7-48ef-b2e6-4b5547545956

import Mathlib
import Definitions.hex_0a.hex_2c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ThetaSeriesExistence_ThetaDerivNe
import Definitions.hex_8a.hex_08.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ThetaSeriesExistence_Development
import Definitions.hex_bb.hex_4c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ThetaSeriesExistence_ThetaA
import Definitions.hex_00.hex_40.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ThetaSeriesExistence_ThetaNz
import Definitions.hex_ed.hex_5b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ThetaSeriesExistence_Reduce
import Definitions.hex_5d.hex_29.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ThetaSeriesExistence_GenEqOf
import Definitions.hex_ee.hex_76.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ThetaSeriesExistence_LatExt
import Definitions.hex_7e.hex_87.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ThetaSeriesExistence_SigmaStarEx
import Theorems.hex_ff.hex_1e.Thm_PI_SSE_genEqOf
import Theorems.hex_d7.hex_dc.Thm_PI_SSE_latExt
import Theorems.hex_67.hex_9b.Thm_PI_SSE_reduceBasis
import Theorems.hex_c4.hex_42.Thm_PI_SSE_sigmaStarEx_of_parts
import Theorems.hex_b0.hex_23.Thm_PI_SSE_thetaA
import Theorems.hex_3b.hex_3a.Thm_PI_SSE_thetaDerivNe


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PI PI.SSE
namespace PI.SSE
theorem _root_.solution : PI.SigmaStarEx :=
  sigmaStarEx_of_parts thetaA thetaDerivNe reduceBasis genEqOf latExt
end PI.SSE
