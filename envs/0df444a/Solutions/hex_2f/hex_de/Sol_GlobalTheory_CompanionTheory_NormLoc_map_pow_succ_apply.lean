-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.NormLoc.map_pow_succ_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T11:31:34.66808+00:00
-- url     : https://prove2.me/submissions/b7da138f-7a3b-42ae-adbd-5e2ada09317d

import Mathlib
import Definitions.hex_ca.hex_05.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_IntegralUnitBaseChange_Development
import Definitions.hex_2c.hex_6c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormMapSecondProperty

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
open Algebra.TensorProduct (includeRight)
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.NormLoc
variable {O O' : Type} [CommRing O] [CommRing O'] [Algebra O O']
variable {R : Type} [CommRing R] [Algebra O R]
namespace GlobalTheory.CompanionTheory.NormLoc
theorem _root_.solution (τ : O' ≃ₐ[O] O') (j : ℕ) (t : O' ⊗[O] R) :
    Algebra.TensorProduct.map ((τ ^ (j + 1) : O' ≃ₐ[O] O').toAlgHom) (AlgHom.id O R) t =
      Algebra.TensorProduct.map τ.toAlgHom (AlgHom.id O R)
        (Algebra.TensorProduct.map ((τ ^ j : O' ≃ₐ[O] O').toAlgHom) (AlgHom.id O R) t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul u r => simp [Algebra.TensorProduct.map_tmul, pow_succ']
  | add x y hx hy => simp only [map_add, hx, hy]
end GlobalTheory.CompanionTheory.NormLoc
