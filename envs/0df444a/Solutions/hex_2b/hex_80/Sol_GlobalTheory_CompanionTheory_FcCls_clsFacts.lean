-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.FcCls.clsFacts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T00:16:56.594019+00:00
-- url     : https://prove2.me/submissions/c90dbfd8-1af7-4d00-9b66-3ced3671fba3

import Mathlib
import Definitions.hex_e5.hex_53.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_FriedrichsKernels_Friedrichs
import Definitions.hex_65.hex_fd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ClosureOperatorFacts
import Theorems.hex_42.hex_66.Thm_GlobalTheory_CompanionTheory_FcCls_cls_congr
import Theorems.hex_7e.hex_47.Thm_GlobalTheory_CompanionTheory_FcCls_cls_unique
import Theorems.hex_3e.hex_4b.Thm_GlobalTheory_CompanionTheory_FcCls_cls_add_smul
import Theorems.hex_6d.hex_64.Thm_GlobalTheory_CompanionTheory_FcCls_rR_cls
import Theorems.hex_39.hex_88.Thm_GlobalTheory_CompanionTheory_FcCls_compLpL_cls

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Filter Topology
open scoped ContDiff ComplexConjugate InnerProductSpace ZeroAtInfty
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FcCls
open PositivityTheory.RgTw (Mat G)
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Fc
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ} [MeasurableSpace (G n)]
namespace GlobalTheory.CompanionTheory.FcCls
theorem _root_.solution : ClsFacts := by
  intro n _ _ μ _ V _ _ hU
  exact ⟨fun f f' hc hc' hf hf' h => cls_unique μ hc hc' hf hf' h,
    fun a f f' hf hf' => cls_add_smul μ a hf hf',
    fun f f' h => cls_congr μ h,
    fun h f hf => rR_cls μ hU h hf,
    fun A f hf => compLpL_cls μ A hf⟩
end GlobalTheory.CompanionTheory.FcCls
