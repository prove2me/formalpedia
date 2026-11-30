-- Prove2me | solution 1 for UpperTheory.V.Loc.Thick.Red.comm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T02:33:10.334546+00:00
-- url     : https://prove2.me/submissions/abda7442-1c30-41eb-a327-1c4a7f0bf02d

import Mathlib
import Definitions.hex_7e.hex_5c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_TypeDeformAlg

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TensorProduct
open UpperTheory UpperTheory.V UpperTheory.V.Loc UpperTheory.V.Loc.Thick
variable {Q E B : Type} [Field Q] [Field E] [CommRing B] [Algebra Q E] [Algebra Q B] [Algebra E B]
  [IsScalarTower Q E B] (π : B →ₐ[E] E)
variable {π}
variable {X X' : Type} [AddCommGroup X] [Module B X] [Module Q X] [AddCommGroup X'] [Module E X'] [Module Q X']
  {p : X →ₗ[Q] X'} {Λ : (B →ₗ[E] E) → X →ₗ[Q] X'}
variable [IsScalarTower Q B X] [IsScalarTower Q E X']
omit [Algebra Q E] [Algebra Q B] [IsScalarTower Q E B] [IsScalarTower Q B X] [IsScalarTower Q E X']
namespace UpperTheory.V.Loc.Thick
namespace Red
theorem _root_.solution (h : Red π p Λ) (g : X →ₗ[B] X) (g' : X' →ₗ[E] X') (hg : ∀ x, p (g x) = g' (p x))
    {f : B →ₗ[E] E} {J : Ideal B} (hf : ∀ j ∈ J, ∀ a, f (a * j) = π a * f j)
    {y : X} (hy : y ∈ (J • ⊤ : Submodule B X)) : Λ f (g y) = g' (Λ f y) := by
  refine Submodule.smul_induction_on (p := fun y => Λ f (g y) = g' (Λ f y)) hy (fun j hj w _ => ?_)
    fun a b ha hb => ?_
  · rw [map_smul, h.form f j (hf j hj), h.form f j (hf j hj), map_smul, hg]
  · simp only [map_add, ha, hb]
end Red
end UpperTheory.V.Loc.Thick
