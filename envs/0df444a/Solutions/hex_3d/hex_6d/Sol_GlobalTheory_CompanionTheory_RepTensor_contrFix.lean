-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RepTensor.contrFix
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T08:55:56.960565+00:00
-- url     : https://prove2.me/submissions/b3380629-a690-4617-906a-acdaadd68407

import Mathlib
import Definitions.hex_85.hex_c8.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_FrameReading_CosetCount
import Definitions.hex_b7.hex_cf.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContractionFixed
import Theorems.hex_c2.hex_60.Thm_GlobalTheory_CompanionTheory_RepTensor_extTensor_left
import Theorems.hex_bd.hex_b8.Thm_GlobalTheory_CompanionTheory_RepTensor_extTensor_right
import Theorems.hex_03.hex_20.Thm_GlobalTheory_CompanionTheory_RepTensor_contr_left
import Theorems.hex_81.hex_cb.Thm_GlobalTheory_CompanionTheory_RepTensor_contr_right
import Theorems.hex_00.hex_04.Thm_P2M_GlobalTheory_CompanionTheory_RepTensor_mem_fixed_iff__36733474a7ed

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.CuspRep
open scoped TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RepTensor
namespace GlobalTheory.CompanionTheory.RepTensor
theorem _root_.solution : PositivityTheory.Rg.BcB.F.Tail.PExp.ContrFix := by
  intro G H V W _ _ _ _ _ _ ρ σ K L v hv
  have hv' := mem_fixed_iff'.1 hv
  refine ⟨fun l => mem_fixed_iff'.2 fun k hk => ?_, fun l => mem_fixed_iff'.2 fun h hh => ?_⟩
  · have h1 := hv' (k, 1) ⟨hk, L.one_mem⟩
    rw [extTensor_left] at h1
    rw [contr_left, h1]
  · have h1 := hv' (1, h) ⟨K.one_mem, hh⟩
    rw [extTensor_right] at h1
    rw [contr_right, h1]
end GlobalTheory.CompanionTheory.RepTensor
