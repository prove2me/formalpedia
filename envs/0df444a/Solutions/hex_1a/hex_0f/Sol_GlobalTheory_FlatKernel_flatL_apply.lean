-- Prove2me | solution 1 for GlobalTheory.FlatKernel.flatL_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T10:34:26.732066+00:00
-- url     : https://prove2.me/submissions/741fd1f8-fad0-4719-9f8c-fc609a3482d7

import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_b1.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatFormKernelHorizontal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
open scoped Real ContDiff
noncomputable section
open GlobalTheory GlobalTheory.FlatKernel
variable {g : ℕ}
namespace GlobalTheory.FlatKernel
theorem _root_.solution (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ) :
    flatL τ z = flatOf τ z := rfl
end GlobalTheory.FlatKernel
