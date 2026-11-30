-- Prove2me | solution 1 for GlobalTheory.FlatKernel.diffAt_det
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T10:54:02.867032+00:00
-- url     : https://prove2.me/submissions/32444f63-4be0-4044-9328-3751f57f53c1

import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_b1.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatFormKernelHorizontal
import Theorems.hex_1a.hex_0f.Thm_GlobalTheory_FlatKernel_flatL_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.FlatKernel.flatL_apply

set_option autoImplicit false
open Matrix MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
open scoped Real ContDiff
noncomputable section
open GlobalTheory GlobalTheory.FlatKernel
variable {g : ℕ}
namespace GlobalTheory.FlatKernel
theorem _root_.solution {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}
    {M : E → Matrix (Fin n) (Fin n) ℝ} {x : E}
    (h : ∀ a c, DifferentiableAt ℝ (fun b => M b a c) x) :
    DifferentiableAt ℝ (fun b => (M b).det) x := by
  simp only [Matrix.det_apply']
  fun_prop
end GlobalTheory.FlatKernel
