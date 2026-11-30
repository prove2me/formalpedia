-- Prove2me | solution 1 for GlobalTheory.Forms.isTorsionFree_balTensor
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T01:06:04.424286+00:00
-- url     : https://prove2.me/submissions/abf7f004-dc2b-43df-804f-1a8e0711a3a3

import Mathlib
import Definitions.hex_64.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_GlActionMemBalFormsOfSemilinear
import Definitions.hex_d5.hex_94.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_NonemptyFiniteRootsOfBimul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TensorProduct
open GlobalTheory GlobalTheory.Forms
variable {O : Type*} [CommRing O] [StarRing O] {X : Type*} [AddCommGroup X] [Module O X]
namespace GlobalTheory.Forms
theorem _root_.solution {w : O} (hw : w + star w = 1) [Module.Finite O X]
    [Module.Projective O X] [Module.IsTorsionFree ℤ O] :
    Module.IsTorsionFree ℤ ((X ⊗[ℤ] X) ⧸ balTensorRel O X) :=
  (balTensorEquiv hw).toIntLinearEquiv.injective.moduleIsTorsionFree _
    (balTensorEquiv hw).toIntLinearEquiv.map_smul
end GlobalTheory.Forms
