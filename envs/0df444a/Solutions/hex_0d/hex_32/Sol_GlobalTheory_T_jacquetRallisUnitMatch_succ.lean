-- Prove2me | solution 1 for GlobalTheory.T.jacquetRallisUnitMatch_succ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T12:46:28.004198+00:00
-- url     : https://prove2.me/submissions/3f05e72d-3905-40a6-b21a-241fbefd409b

import Mathlib
import Definitions.hex_0d.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_JacquetRallisUnitMatchSucc
import Definitions.hex_5f.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsTestRep
import Definitions.hex_9d.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_JacquetRallisUnitMatchSuccStatement
import Theorems.hex_9e.hex_2c.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_apply
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_81.hex_36.Thm_GlobalTheory_JR_UnitStep_unitMatch_succ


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
theorem _root_.solution : WeilEt → GammaOne → ∀ r : ℕ, FourierMatch (r + 1) → UnitMatch r → UnitMatch (r + 1) := by
  first | exact @GlobalTheory.JR.UnitStep.unitMatch_succ | exact GlobalTheory.JR.UnitStep.unitMatch_succ | (intros; apply GlobalTheory.JR.UnitStep.unitMatch_succ <;> assumption)
end _root_.GlobalTheory.T
