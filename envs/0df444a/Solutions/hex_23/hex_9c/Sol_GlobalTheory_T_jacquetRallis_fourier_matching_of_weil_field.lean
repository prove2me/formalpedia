-- Prove2me | solution 1 for GlobalTheory.T.jacquetRallis_fourier_matching_of_weil_field
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T00:27:54.901606+00:00
-- url     : https://prove2.me/submissions/a03c62f9-f3b9-4158-8be9-80dacdb6449a

import Mathlib
import Definitions.hex_7f.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_JacquetRallisFourierMatchingOfWeilField
import Definitions.hex_5f.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsTestRep
import Definitions.hex_bd.hex_94.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_JacquetRallisFourierMatchingOfWeilFieldStatement
import Theorems.hex_9e.hex_2c.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_apply
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_91.hex_cd.Thm_GlobalTheory_JR_fourierMatch_of_weilField


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.JR Matrix MeasureTheory Filter Topology
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : WeilField → ∀ r, FourierMatch r := by
  first | exact @GlobalTheory.JR.fourierMatch_of_weilField | exact GlobalTheory.JR.fourierMatch_of_weilField | (intros; apply GlobalTheory.JR.fourierMatch_of_weilField <;> assumption)
end _root_.GlobalTheory.T
