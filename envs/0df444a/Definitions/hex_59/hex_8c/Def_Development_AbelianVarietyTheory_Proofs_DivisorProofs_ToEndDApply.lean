-- Prove2me | Definitions.hex_59.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToEndDApply
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToEndDApply
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-27T09:49:44.163702+00:00
-- url     : https://prove2.me/theorems/598c7c5f-faae-46cb-b89c-2d6f9f144e17
-- title:
--   To End DApply
-- statement:
--   Definitions and structural lemmas for To End DApply, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ToEndDApply.lean

import Mathlib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace GlobalTheory.LocFinIso
def subK {G : Type} [Group G] (K : Set G) (h1 : (1 : G) ∈ K)
    (hmul : ∀ k ∈ K, ∀ k' ∈ K, k * k' ∈ K) : Submonoid G where
  carrier := K
  one_mem' := h1
  mul_mem' := fun {a b} ha hb => hmul a ha b hb
def repD {G : Type} [Group G] {V : Type} [AddCommGroup V] [Module ℂ V]
    (ρ : G →* Module.End ℂ V) (D : Submodule ℂ V) (K : Set G) (h1 : (1 : G) ∈ K)
    (hmul : ∀ k ∈ K, ∀ k' ∈ K, k * k' ∈ K) (hst : ∀ k ∈ K, ∀ x ∈ D, ρ k x ∈ D) :
    Representation ℂ (subK K h1 hmul) D where
  toFun k := (ρ k).restrict (fun x hx => hst k k.2 x hx)
  map_one' := by ext x; simp [LinearMap.restrict_apply]
  map_mul' := fun a b => by ext x; simp [LinearMap.restrict_apply, Module.End.mul_apply]
noncomputable def leftMul {G : Type} {m : ℕ} (A : G → Matrix (Fin m) (Fin m) ℂ) (g : G) :
    EuclideanSpace ℂ (Fin (m * m)) →L[ℂ] EuclideanSpace ℂ (Fin (m * m)) :=
  Matrix.toEuclideanCLM (n := Fin (m * m)) (𝕜 := ℂ) (Matrix.reindex finProdFinEquiv finProdFinEquiv
    (Matrix.kroneckerMap (· * ·) (A g) (1 : Matrix (Fin m) (Fin m) ℂ)))
section
variable {G : Type} [Group G] {V : Type} [AddCommGroup V] [Module ℂ V]
    (ρ : G →* Module.End ℂ V) (D : Submodule ℂ V) (K : Set G) (h1 : (1 : G) ∈ K)
    (hmul : ∀ k ∈ K, ∀ k' ∈ K, k * k' ∈ K) (hst : ∀ k ∈ K, ∀ x ∈ D, ρ k x ∈ D)
noncomputable def toEndD
    (g : (repD ρ D K h1 hmul hst).asModule →ₗ[MonoidAlgebra ℂ (subK K h1 hmul)]
      (repD ρ D K h1 hmul hst).asModule) : D →ₗ[ℂ] D where
  toFun u := (repD ρ D K h1 hmul hst).asModuleEquiv (g ((repD ρ D K h1 hmul hst).asModuleEquiv.symm u))
  map_add' u v := by simp
  map_smul' c u := by
    rw [Representation.asModuleEquiv_symm_map_smul, g.map_smul, Representation.asModuleEquiv_map_smul]
    simp
end
end GlobalTheory.LocFinIso


