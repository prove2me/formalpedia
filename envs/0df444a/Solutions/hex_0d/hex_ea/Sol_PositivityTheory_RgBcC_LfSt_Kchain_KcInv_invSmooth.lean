-- Prove2me | solution 1 for PositivityTheory.RgBcC.LfSt.Kchain.KcInv.invSmooth
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T17:47:54.509108+00:00
-- url     : https://prove2.me/submissions/082bb10a-90a3-45a7-935f-560a4d3b2bf2

import Definitions.hex_4a.hex_2d.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_GLMatrixDerivatives_KchainSt
import Definitions.hex_90.hex_e4.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_GLMatrixDerivatives_InvContDiffOn
import Theorems.hex_74.hex_c4.Thm_PositivityTheory_RgBcC_LfSt_Kchain_KcInv_det_contDiff
import Theorems.hex_3d.hex_a3.Thm_P2M_PositivityTheory_RgBcC_LfSt_Kchain_KcInv_isOpen_GLs__18eb2cf44c77
import Theorems.hex_aa.hex_5d.Thm_PositivityTheory_RgBcC_LfSt_Kchain_KcInv_inv_contDiffOn
import Theorems.hex_2b.hex_e5.Thm_PositivityTheory_RgBcC_LfSt_Kchain_KcInv_star_contDiff
import Theorems.hex_28.hex_02.Thm_PositivityTheory_RgBcC_LfSt_Kchain_KcInv_conjT_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset
open scoped ContDiff ComplexConjugate ComplexOrder
open PositivityTheory PositivityTheory.RgBcC PositivityTheory.RgBcC.LfSt PositivityTheory.RgBcC.LfSt.Kchain PositivityTheory.RgBcC.LfSt.Kchain.KcInv
open PositivityTheory.RgBcC PositivityTheory.RgBcC.LfSt PositivityTheory.RgBcC.LfSt.Kchain
open PositivityTheory.RgTw (Mat G th tw hb)
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {s : Set E}
namespace PositivityTheory.RgBcC.LfSt.Kchain.KcInv
theorem _root_.solution : InvSmooth := by
  intro n
  refine ⟨isOpen_GLs', inv_contDiffOn, ?_, det_contDiff, star_contDiff⟩
  exact inv_contDiffOn.comp star_contDiff.contDiffOn fun y hy => conjT_mem hy
end PositivityTheory.RgBcC.LfSt.Kchain.KcInv
