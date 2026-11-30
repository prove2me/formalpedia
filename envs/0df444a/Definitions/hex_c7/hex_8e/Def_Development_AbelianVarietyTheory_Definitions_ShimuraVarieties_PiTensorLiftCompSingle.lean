-- Prove2me | Definitions.hex_c7.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_PiTensorLiftCompSingle
-- name    : Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_PiTensorLiftCompSingle
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-27T11:45:21.036383+00:00
-- url     : https://prove2.me/theorems/c78e3224-fa1e-4f1d-9bf8-599a67390a31
-- title:
--   Pi Tensor Lift Comp Single
-- statement:
--   Definitions and structural lemmas for Pi Tensor Lift Comp Single, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/ShimuraVarieties/PiTensorLiftCompSingle.lean

import Mathlib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TensorProduct PiTensorProduct
namespace GlobalTheory
noncomputable section
universe u v w
variable {A : Type u} [CommRing A] {σ : Type w} [Fintype σ] [DecidableEq σ] {X : σ → Type v}
  [∀ s, CommRing (X s)] [∀ s, Algebra A (X s)] {S : Type*} [CommRing S] [Algebra A S]
def piTensorLift (f : ∀ s, X s →ₐ[A] S) : (⨂[A] s, X s) →ₐ[A] S :=
  liftAlgHom ((MultilinearMap.mkPiAlgebra A σ S).compLinearMap fun s => (f s).toLinearMap)
    (by simp) (fun x y => by simp [Finset.prod_mul_distrib])
omit [DecidableEq σ] in

@[simp] theorem piTensorLift_tprod (f : ∀ s, X s →ₐ[A] S) (x : ∀ s, X s) :
    piTensorLift f (tprod A x) = ∏ s, f s (x s) := by
  refine (PiTensorProduct.lift.tprod x).trans ?_
  simp
@[simp] theorem piTensorLift_comp_single (f : ∀ s, X s →ₐ[A] S) (s : σ) :
    (piTensorLift f).comp (singleAlgHom s) = f s := by
  ext x
  rw [AlgHom.comp_apply, singleAlgHom_apply, piTensorLift_tprod,
    Finset.prod_eq_single s (fun t _ ht => by simp [Pi.mulSingle_eq_of_ne ht]) (by simp)]
  simp
variable (A X S) in

@[simps] def piTensorHomEquiv : ((⨂[A] s, X s) →ₐ[A] S) ≃ ∀ s, X s →ₐ[A] S where
  toFun f s := f.comp (singleAlgHom s)
  invFun := piTensorLift
  left_inv _ := PiTensorProduct.algHom_ext fun s => by simp
  right_inv f := funext fun s => by simp
end
end GlobalTheory


