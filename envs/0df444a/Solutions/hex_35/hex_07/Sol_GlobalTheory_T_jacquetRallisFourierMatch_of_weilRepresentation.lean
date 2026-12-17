-- Prove2me | solution 1 for GlobalTheory.T.jacquetRallisFourierMatch_of_weilRepresentation
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T22:42:00.064102+00:00
-- url     : https://prove2.me/submissions/0ca268e8-bf18-4640-9fde-ec3f118ad60a

import Mathlib
import Definitions.hex_70.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_JacquetRallisFourierMatchOfWeilRepresentation
import Definitions.hex_5f.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsTestRep
import Definitions.hex_6b.hex_86.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_JacquetRallisFourierMatchOfWeilRepresentationStatement
import Theorems.hex_9e.hex_2c.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_apply
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_43.hex_4b.Thm_GlobalTheory_JR_fourierMatch_of_weil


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
theorem _root_.solution : WeilEt → RankOne → GammaOne → ∀ r, FourierMatch r := by
  first | exact @GlobalTheory.JR.fourierMatch_of_weil | exact GlobalTheory.JR.fourierMatch_of_weil | (intros; apply GlobalTheory.JR.fourierMatch_of_weil <;> assumption)
end _root_.GlobalTheory.T
