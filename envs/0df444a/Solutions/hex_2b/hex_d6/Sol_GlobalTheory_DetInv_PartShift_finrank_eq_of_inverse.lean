-- Prove2me | solution 1 for GlobalTheory.DetInv.PartShift.finrank_eq_of_inverse
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T10:44:04.532516+00:00
-- url     : https://prove2.me/submissions/235dd33e-1c11-435e-a249-8bcf3b21e010

import Mathlib
import Definitions.hex_44.hex_db.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsBasisOfBot
import Definitions.hex_e5.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SandwichDatumScalarAction
import Definitions.hex_ba.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankEqOfInverse

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.SandwichMaps GlobalTheory.DetInv Matrix TensorProduct
open GlobalTheory GlobalTheory.DetInv GlobalTheory.DetInv.PartShift
variable {O : Type} [CommRing O] (C : Type) [Field C] [Algebra O C]
  {Γ Λ : Type} [CommRing Γ] [CommRing Λ] {h h' : ℕ}
  {ρ : Γ → Matrix (Fin h) (Fin h) O} {ρ' : Λ → Matrix (Fin h') (Fin h') O}
  {π : Γ →+* Λ} {e : Γ} {P : Matrix (Fin h') (Fin h) O} {I : Matrix (Fin h) (Fin h') O}
namespace GlobalTheory.DetInv.PartShift
theorem _root_.solution {R M N : Type} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (f : M →ₗ[R] N) (g : N →ₗ[R] M)
    {S : Submodule R M} {S' : Submodule R N}
    (h1 : ∀ x ∈ S, f x ∈ S' ∧ g (f x) = x) (h2 : ∀ y ∈ S', g y ∈ S ∧ f (g y) = y) :
    Module.finrank R S' = Module.finrank R S := by
  refine LinearEquiv.finrank_eq (LinearEquiv.ofLinear (g.restrict fun y hy => (h2 y hy).1)
    (f.restrict fun x hx => (h1 x hx).1) ?_ ?_)
  · ext x : 2
    exact (h1 x.1 x.2).2
  · ext y : 2
    exact (h2 y.1 y.2).2
end GlobalTheory.DetInv.PartShift
