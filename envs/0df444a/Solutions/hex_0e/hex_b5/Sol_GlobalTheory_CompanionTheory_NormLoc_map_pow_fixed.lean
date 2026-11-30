-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.NormLoc.map_pow_fixed
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T11:41:35.285041+00:00
-- url     : https://prove2.me/submissions/fbc808b9-edad-4c12-ae25-a07487b7daab

import Mathlib
import Definitions.hex_ca.hex_05.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_IntegralUnitBaseChange_Development
import Definitions.hex_2c.hex_6c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormMapSecondProperty
import Theorems.hex_2f.hex_de.Thm_GlobalTheory_CompanionTheory_NormLoc_map_pow_succ_apply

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
theorem _root_.solution (τ : O' ≃ₐ[O] O') (s : O' ⊗[O] R)
    (hs : Algebra.TensorProduct.map τ.toAlgHom (AlgHom.id O R) s = s) (j : ℕ) :
    Algebra.TensorProduct.map ((τ ^ j : O' ≃ₐ[O] O').toAlgHom) (AlgHom.id O R) s = s := by
  induction j with
  | zero =>
    clear hs
    induction s using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | tmul x r => simp
    | add x y hx hy => rw [map_add, hx, hy]
  | succ j ih => rw [GlobalTheory.CompanionTheory.NormLoc.map_pow_succ_apply, ih, hs]
end GlobalTheory.CompanionTheory.NormLoc
