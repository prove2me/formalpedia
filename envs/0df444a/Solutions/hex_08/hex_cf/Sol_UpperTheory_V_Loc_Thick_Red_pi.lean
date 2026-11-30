-- Prove2me | solution 1 for UpperTheory.V.Loc.Thick.Red.pi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T02:33:11.072232+00:00
-- url     : https://prove2.me/submissions/362eb279-951a-4106-b3f0-f106941b424a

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
omit [Algebra Q E] [Algebra Q B] [IsScalarTower Q E B]
namespace UpperTheory.V.Loc.Thick
namespace Red
theorem _root_.solution (h : Red π p Λ) (n : Type) [Fintype n] : Red π (p.compLeft n) fun f => (Λ f).compLeft n where
  surj y := by
    choose x hx using fun i => h.surj (y i)
    exact ⟨x, funext hx⟩
  smul a x := funext fun i => h.smul a (x i)
  ker x hx := by
    classical
    rw [← Finset.univ_sum_single x]
    refine Submodule.sum_mem _ fun i _ => ?_
    refine Submodule.smul_induction_on
      (p := fun w => (Pi.single i w : n → X) ∈ (RingHom.ker π • ⊤ : Submodule B (n → X)))
      (h.ker (x i) (congrFun hx i)) (fun j hj w _ => ?_) fun a b ha hb => ?_
    · rw [Pi.single_smul]; exact Submodule.smul_mem_smul hj trivial
    · rw [Pi.single_add]; exact Submodule.add_mem _ ha hb
  form f j hf x := funext fun i => h.form f j hf (x i)
end Red
end UpperTheory.V.Loc.Thick
