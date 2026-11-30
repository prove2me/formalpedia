-- Prove2me | solution 1 for GlobalTheory.Forms.exists_linearMap_lift_of_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T01:26:18.240712+00:00
-- url     : https://prove2.me/submissions/93516547-2539-4ecb-9097-f074cd6fd3a1

import Mathlib
import Definitions.hex_64.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_GlActionMemBalFormsOfSemilinear
import Definitions.hex_d5.hex_94.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_NonemptyFiniteRootsOfBimul
import Theorems.hex_75.hex_95.Thm_GlobalTheory_Forms_projective_of_int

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
variable (O : Type*) [CommRing O] (X : Type*) [AddCommGroup X] [Module O X]
variable {O X}
namespace GlobalTheory.Forms
theorem _root_.solution [IsDedekindDomain O] [Module.Finite ℤ O] [Module.Finite ℤ X]
    [Module.IsTorsionFree ℤ X] {N N' : Type*} [AddCommGroup N] [Module O N] [AddCommGroup N']
    [Module O N'] (p : N →ₗ[O] N') (hp : Function.Surjective p) (f : X →ₗ[O] N') :
    ∃ g : X →ₗ[O] N, ∀ x, p (g x) = f x := by
  have := projective_of_int O X
  obtain ⟨g, hg⟩ := Module.projective_lifting_property p f hp
  exact ⟨g, fun x => congr($hg x)⟩
end GlobalTheory.Forms
