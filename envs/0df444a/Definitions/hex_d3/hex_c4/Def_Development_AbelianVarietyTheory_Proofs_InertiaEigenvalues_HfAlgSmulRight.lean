-- Prove2me | Definitions.hex_d3.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HfAlgSmulRight
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HfAlgSmulRight
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-27T12:39:25.552333+00:00
-- url     : https://prove2.me/theorems/d3c475c7-9109-41fc-83ee-dd1683f7bd09
-- title:
--   Hf Alg Smul Right
-- statement:
--   Definitions and structural lemmas for Hf Alg Smul Right, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/HfAlgSmulRight.lean

import Mathlib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped BigOperators
namespace GlobalTheory.HermNbr
variable {O K : Type} [CommRing O] [Field K] [Algebra O K] {r : ℕ}
def hf (cK : K ≃+* K) (J : Matrix (Fin r) (Fin r) K) (x y : Fin r → K) : K :=
  (fun i => cK (x i)) ⬝ᵥ (J.mulVec y)
open scoped BigOperators in
variable {O K : Type} [CommRing O] [Field K] [Algebra O K] {r : ℕ} in
theorem _root_.GlobalTheory.HermNbr.hf_add_right (cK : K ≃+* K) (J : Matrix (Fin r) (Fin r) K)
    (x y z : Fin r → K) :
    _root_.GlobalTheory.HermNbr.hf cK J x (y + z) =
      _root_.GlobalTheory.HermNbr.hf cK J x y + _root_.GlobalTheory.HermNbr.hf cK J x z := by
  simp only [_root_.GlobalTheory.HermNbr.hf, Matrix.mulVec_add, dotProduct, Pi.add_apply,
    mul_add, Finset.sum_add_distrib]
open scoped BigOperators in
variable {O K : Type} [CommRing O] [Field K] [Algebra O K] {r : ℕ} in
theorem _root_.GlobalTheory.HermNbr.hf_smul_right (cK : K ≃+* K)
    (J : Matrix (Fin r) (Fin r) K) (a : K) (x y : Fin r → K) :
    _root_.GlobalTheory.HermNbr.hf cK J x (a • y) = a * _root_.GlobalTheory.HermNbr.hf cK J x y := by
  simp only [_root_.GlobalTheory.HermNbr.hf, dotProduct, Matrix.mulVec_smul, Pi.smul_apply,
    smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring
open scoped BigOperators in
variable {O K : Type} [CommRing O] [Field K] [Algebra O K] {r : ℕ} in
theorem _root_.GlobalTheory.HermNbr.hf_algSmul_right (cK : K ≃+* K)
    (J : Matrix (Fin r) (Fin r) K) (a : O)
    (x y : Fin r → K) :
    _root_.GlobalTheory.HermNbr.hf cK J x (a • y) =
      algebraMap O K a * _root_.GlobalTheory.HermNbr.hf cK J x y := by
  rw [← algebraMap_smul K a y, _root_.GlobalTheory.HermNbr.hf_smul_right]
def perp (cK : K ≃+* K) (J : Matrix (Fin r) (Fin r) K) (L : Submodule O (Fin r → K))
    (v : Fin r → K) : Submodule O (Fin r → K) where
  carrier := {x | x ∈ L ∧ hf cK J v x ∈ (algebraMap O K).range}
  add_mem' := fun {a b} ha hb => ⟨L.add_mem ha.1 hb.1, by
    rw [hf_add_right]; exact add_mem ha.2 hb.2⟩
  zero_mem' := ⟨L.zero_mem, by
    have := hf_smul_right cK J 0 v 0
    simp only [zero_smul, zero_mul] at this
    rw [this]; exact zero_mem _⟩
  smul_mem' := fun a x hx => ⟨L.smul_mem a hx.1, by
    rw [hf_algSmul_right]; exact mul_mem ⟨a, rfl⟩ hx.2⟩
def nb (cK : K ≃+* K) (J : Matrix (Fin r) (Fin r) K) (L : Submodule O (Fin r → K))
    (v : Fin r → K) : Submodule O (Fin r → K) :=
  perp cK J L v ⊔ Submodule.span O {v}
def IsSD (cK : K ≃+* K) (J : Matrix (Fin r) (Fin r) K) (L : Submodule O (Fin r → K)) : Prop :=
  ∀ x, x ∈ L ↔ ∀ y ∈ L, hf cK J x y ∈ (algebraMap O K).range
noncomputable def idx (ϖ : O) (L : Submodule O (Fin r → K)) : ℕ :=
  (L.map (ϖ • (LinearMap.id : (Fin r → K) →ₗ[O] (Fin r → K)))).toAddSubgroup.relIndex
    L.toAddSubgroup
def Good (cK : K ≃+* K) (J : Matrix (Fin r) (Fin r) K) (ϖ : O) (N : ℕ)
    (L : Submodule O (Fin r → K)) : Prop :=
  IsSD cK J L ∧ (∀ x : Fin r → K, ∃ k : ℕ, (ϖ ^ k) • x ∈ L) ∧ idx ϖ L = N
def IsStep (cK : K ≃+* K) (J : Matrix (Fin r) (Fin r) K) (ϖ : O)
    (L : Submodule O (Fin r → K)) (v : Fin r → K) : Prop :=
  v ∉ L ∧ ϖ • v ∈ L ∧ hf cK J v v ∈ (algebraMap O K).range
def Nbrs (cK : K ≃+* K) (J : Matrix (Fin r) (Fin r) K) (ϖ : O)
    (L : Submodule O (Fin r → K)) : Set (Submodule O (Fin r → K)) :=
  {L' | ∃ v, IsStep cK J ϖ L v ∧ L' = nb cK J L v}
end GlobalTheory.HermNbr


