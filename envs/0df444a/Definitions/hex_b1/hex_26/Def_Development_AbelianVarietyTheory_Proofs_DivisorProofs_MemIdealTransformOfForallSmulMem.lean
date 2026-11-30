-- Prove2me | Definitions.hex_b1.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemIdealTransformOfForallSmulMem
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemIdealTransformOfForallSmulMem
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-27T11:47:42.51955+00:00
-- url     : https://prove2.me/theorems/b126398c-549d-4cc9-a7aa-7fe2332f9db9
-- title:
--   Mem Ideal Transform Of Forall Smul Mem
-- statement:
--   Definitions and structural lemmas for Mem Ideal Transform Of Forall Smul Mem, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemIdealTransformOfForallSmulMem.lean

import Mathlib
import Definitions.hex_e0.hex_9b.Def_ReciprocityTheory_CommutativeAlgebra_CohenMacaulay_ModDepthGE
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing TensorProduct Pointwise
namespace GlobalTheory
def idealTransform (S : Type) [CommRing S] (I : Ideal S) (A : Type) [CommRing A] [Algebra S A] :
    Subalgebra S (FractionRing S ⊗[S] A) where
  carrier := {z | ∃ k : ℕ, ∀ a ∈ I ^ k,
    a • z ∈ (Algebra.TensorProduct.includeRight : A →ₐ[S] FractionRing S ⊗[S] A).range}
  mul_mem' := by
    rintro z w ⟨k, hk⟩ ⟨l, hl⟩
    refine ⟨k + l, fun a ha => ?_⟩
    rw [pow_add] at ha
    refine Submodule.mul_induction_on ha (fun b hb c hc => ?_) (fun u v hu hv => ?_)
    · rw [← smul_mul_smul_comm]
      exact mul_mem (hk b hb) (hl c hc)
    · rw [add_smul]; exact add_mem hu hv
  add_mem' := by
    rintro z w ⟨k, hk⟩ ⟨l, hl⟩
    refine ⟨max k l, fun a ha => ?_⟩
    rw [smul_add]
    exact add_mem (hk a (Ideal.pow_le_pow_right (le_max_left _ _) ha))
      (hl a (Ideal.pow_le_pow_right (le_max_right _ _) ha))
  algebraMap_mem' := by
    intro r
    refine ⟨0, fun a _ => ?_⟩
    exact ⟨algebraMap S A (a * r), by simp [Algebra.algebraMap_eq_smul_one, Algebra.TensorProduct.one_def, smul_tmul', mul_smul]⟩
end GlobalTheory


