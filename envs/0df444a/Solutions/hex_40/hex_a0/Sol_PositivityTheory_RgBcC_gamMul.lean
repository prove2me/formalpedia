-- Prove2me | solution 1 for PositivityTheory.RgBcC.gamMul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T12:12:59.629194+00:00
-- url     : https://prove2.me/submissions/d5181518-e023-420f-b9ac-efae73ce1906

import Definitions.hex_50.hex_76.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_ComplexMatrixCalculus_SwapLaws
import Definitions.hex_35.hex_e1.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_ComplexMatrixCalculus_ContractionDerivatives_ContractLeftMap
import Theorems.hex_a3.hex_fd.Thm_P2M_PositivityTheory_RgBcC_Cxb_map_comp__52544e1dfef0
import Theorems.hex_13.hex_9f.Thm_PositivityTheory_RgBcC_Cxb_gamM_eq
import Theorems.hex_c7.hex_35.Thm_PositivityTheory_RgBcC_Cxb_matL_mul
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Reformulated.AutPerF.Bst.map_id



set_option autoImplicit false
noncomputable section
open Matrix
open PositivityTheory PositivityTheory.RgBcC
open PositivityTheory.RgBcC.Cxb
namespace PositivityTheory.RgBcC
theorem _root_.solution : GamMul := by
  intro n
  refine ⟨?_, fun g h => ?_⟩
  · rw [gamM_eq, Matrix.toLin'_one, ExteriorAlgebra.map_id]
    exact LinearMap.toMatrix_id _
  · rw [gamM_eq, gamM_eq, gamM_eq, Matrix.toLin'_mul, map_comp', AlgHom.comp_toLinearMap, ← matL_mul]
    rfl
end PositivityTheory.RgBcC
