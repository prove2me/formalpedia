-- Prove2me | Definitions.hex_b6.hex_62.Def_GroundTheory_AutomorphicForms_GL2_GJGlobalUnfoldRank
-- name    : GroundTheory_AutomorphicForms_GL2_GJGlobalUnfoldRank
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-27T11:17:44.292862+00:00
-- url     : https://prove2.me/theorems/b662a86e-1f79-40ca-93f5-a47421bfc964
-- title:
--   GJGlobal Unfold Rank
-- statement:
--   Definitions and structural lemmas for GJGlobal Unfold Rank, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJGlobalUnfoldRank.lean

import Mathlib
import Definitions.hex_93.hex_4b.Def_GroundTheory_PowerSubgroups_CountableNeighbourhoods_SingleMemInitialCoordSubspace
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Function Module
namespace GroundTheory.Automorphic.GJGlobal
namespace RankDecomp
variable {K : Type*} [Field K] {n : ℕ} (k : ℕ)
def U0 : Submodule K (Fin n → K) := by
  first
  | exact @GroundTheory.Variant₂.N1.initialCoordSubspace _ _ _ k
  | exact GroundTheory.Variant₂.N1.initialCoordSubspace ..
  | (intros; apply GroundTheory.Variant₂.N1.initialCoordSubspace <;> assumption)
variable {k}
theorem single_mem_U0 {j : Fin n} (hj : (j : ℕ) < k) (c : K) : (Pi.single j c : Fin n → K) ∈ U0 k := by
  intro i hi
  rw [Pi.single_apply, if_neg (by rintro rfl; omega)]
def IsBlockUpper (k : ℕ) (M : Matrix (Fin n) (Fin n) K) : Prop :=
  ∀ i j : Fin n, k ≤ (i : ℕ) → (j : ℕ) < k → M i j = 0
theorem isBlockUpper_iff {M : Matrix (Fin n) (Fin n) K} :
    IsBlockUpper k M ↔ ∀ v ∈ U0 k, M.mulVec v ∈ U0 k := by
  classical
  constructor
  · intro hM v hv i hi
    simp only [Matrix.mulVec, dotProduct]
    refine Finset.sum_eq_zero fun j _ => ?_
    by_cases hj : (j : ℕ) < k
    · rw [hM i j hi hj, zero_mul]
    · rw [hv j (not_lt.1 hj), mul_zero]
  · intro h i j hi hj
    have := h _ (single_mem_U0 hj 1) i hi
    simpa [Matrix.mulVec_single_one] using this
variable (k) in

def parabolic : Subgroup (GL (Fin n) K) where
  carrier := {γ | IsBlockUpper k (γ : Matrix (Fin n) (Fin n) K) ∧
    IsBlockUpper k ((γ⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)}
  mul_mem' := by
    rintro a b ⟨ha1, ha2⟩ ⟨hb1, hb2⟩
    rw [isBlockUpper_iff] at ha1 ha2 hb1 hb2
    refine ⟨isBlockUpper_iff.2 fun v hv => ?_, isBlockUpper_iff.2 fun v hv => ?_⟩
    · rw [Units.val_mul, ← Matrix.mulVec_mulVec]
      exact ha1 _ (hb1 v hv)
    · rw [mul_inv_rev, Units.val_mul, ← Matrix.mulVec_mulVec]
      exact hb2 _ (ha2 v hv)
  one_mem' := by
    refine ⟨fun i j hi hj => ?_, fun i j hi hj => ?_⟩ <;>
    · simp only [inv_one, Units.val_one]
      rw [Matrix.one_apply, if_neg (by intro h; subst h; omega)]
  inv_mem' := by
    rintro a ⟨h1, h2⟩
    exact ⟨h2, by simpa using h1⟩
def kerM (Z : Matrix (Fin n) (Fin n) K) : Submodule K (Fin n → K) :=
  LinearMap.ker Z.mulVecLin
variable (k) in

def R : Set (Matrix (Fin n) (Fin n) K) :=
  {Z | (∀ i j : Fin n, (j : ℕ) < k → Z i j = 0) ∧ Z.rank = n - k}
theorem rank_mul_GL (Z : Matrix (Fin n) (Fin n) K) (γ : GL (Fin n) K) :
    (Z * (γ : Matrix (Fin n) (Fin n) K)).rank = Z.rank :=
  Matrix.rank_mul_eq_left_of_isUnit_det _ _ (Matrix.isUnits_det_units γ)
variable (k) in

def mulMap (S : Set (GL (Fin n) K)) (x : S × R (K := K) (n := n) k) :
    {ξ : Matrix (Fin n) (Fin n) K // ξ.rank = n - k} :=
  ⟨x.2.1 * ((x.1 : GL (Fin n) K) : Matrix (Fin n) (Fin n) K), by rw [rank_mul_GL]; exact x.2.2.2⟩
end RankDecomp
end GroundTheory.Automorphic.GJGlobal


