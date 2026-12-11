-- Prove2me | solution 1 for GlobalTheory.discreteSeriesCoef_pointwiseBound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-10T20:59:03.12373+00:00
-- url     : https://prove2.me/submissions/5daa3610-1516-4497-9a75-324546cc2456

import Mathlib
import Definitions.hex_00.hex_d8.Def_Development_AbelianVarietyTheory_Statements_DiscreteSeriesShifts_ThmBpDS
import Definitions.hex_06.hex_77.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_PointwiseBoundDiscreteSeriesCoefficientsStatement
import Definitions.hex_83.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_BesselXiIntegrableHolds
import Definitions.hex_bf.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_ActualClassesCompactSupport
import Definitions.hex_12.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_DiscreteSeriesCoefPointwiseBoundUnconditional
import Theorems.hex_14.hex_d9.Thm_GlobalTheory_T_pointwiseBound_discreteSeries_coefficients
import Theorems.hex_6a.hex_7b.Thm_GlobalTheory_actualClasses_compactSupport
import Theorems.hex_d7.hex_05.Thm_GlobalTheory_besselXiIntegrable_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open BpJoin
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution : ThmBpDS :=
  GlobalTheory.T.pointwiseBound_discreteSeries_coefficients GlobalTheory.besselXiIntegrable_holds GlobalTheory.actualClasses_compactSupport
end GlobalTheory
