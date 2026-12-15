-- Prove2me | Definitions.hex_f4.hex_19.Def_NCTSof02
-- name    : NCTSof02
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-14T06:52:35.591492+00:00
-- url     : https://prove2.me/theorems/f419b01f-09ab-5550-a13a-840948945b59
-- title:
--   Transport of games and conditionally linear distributions
-- statement:
--   Reindexing questions and answers transports strategies while preserving their values. Register subspaces and conditionally linear functions describe the distributions that a verifier may sample. Their closure properties let the construction combine such samplers.
-- source:
--   Thomas Vidick, MIPRE-formalization (Apache-2.0), adapted for Lean 4.33.1. https://github.com/vidick/MIPRE-formalization/blob/5926bdff5db621f44682a101007ef2fe3ae8d970/MIPRE/Foundations/CL/Closure.lean
--   Companion modules in the same revision include MIPRE.Foundations.GameTransport, MIPRE.Foundations.GameDescription, MIPRE.Foundations.CL.Register, MIPRE.Foundations.CL.Basic.

import Mathlib.LinearAlgebra.Pi
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Real.Basic
import Definitions.hex_94.hex_aa.Def_NCTSof01

/- MIPRE.Foundations.GameTransport -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/


section

/-!
# Transport of games and strategies

Bookkeeping lemmas about the quantum value under changes of presentation of a game, used to
identify a verifier's game with its tabulation as a game description and to compare the same
game under different answer-length bounds (blueprint `rem:compression-abstract`):

* **Relabeling.** `quantumValue_eq_of_equiv`: two games related by equivalences of their four
  alphabets, with matching distribution and decision predicate, have the same quantum value.
  Strategies are transported by `TensorProductStrategy.relabel`.
* **Monotonicity.** `quantumValue_mono`: accepting more answer tuples, on the same alphabets
  and distribution, can only raise the value.
* **Answer extension.** `quantumValue_extendAnswers`: enlarging the answer alphabets by
  answers that are always rejected does not change the value. From the small game to the
  large one a strategy extends by zero operators (`ProjectiveMeasurement.extend`); from the
  large game to the small one the new answers are merged into an old one
  (`ProjectiveMeasurement.merge`), which needs the orthogonality of the outcomes of a
  projective measurement (`ProjectiveMeasurement.mul_eq_zero_of_ne`) and can only raise the
  value.
* The synchronous counterparts for PCC strategies: `SyncStrategy.relabel` plays a strategy
  through a relabeling of the questions and of the answers, keeping the value
  (`value_relabel`) and the commutation condition (`isPCC_relabel`), whence
  `syncValue_eq_of_equiv` by the same two-sided `iSup` argument as `quantumValue_eq_of_equiv`;
  `SyncStrategy.extend` keeps the value and the PCC property; and the constant strategy
  `SyncStrategy.const` is PCC with value the acceptance mass of a fixed answer pair.

The synchronous relabeling is what carries a value-`1` PCC strategy of a verifier's game to a
tabulation of it as a game description, which is item 1 of blueprint `thm:halting`; the
consumer is `MIPRE.Foundations.SyncTransport`.
In a bipartite model (`MIPRE/Foundations/BipartiteModel.lean`) a strategy is a POVM family in each
player's algebra, and its transports are the adapter of `MIPRE/Foundations/GameAdapt.lean` with
answer maps that are equivalences (`BipartiteModel.povmValue_relabel`), embeddings or
coarse-grainings; the value transports themselves are carried, for `val*` and for `ω_co` at once,
by `MIPRE.ValueModel`, whose tensor fields are the lemmas here and whose commuting fields are
those of `MIPRE/Foundations/CommutingTransport.lean`.
-/

namespace MIPRE

open Matrix Kronecker
open scoped ComplexOrder

/-! ## Projective measurements: relabeling, zero extension, merging -/

namespace ProjectiveMeasurement

variable {X A : Type*} [Fintype A] {𝒜 : Type*} [Ring 𝒜] [StarRing 𝒜]

/-- Relabel the questions along a function and the answers along an equivalence. -/
def reindex {X' A' : Type*} [Fintype A'] (P : ProjectiveMeasurement X A 𝒜) (eX : X' → X)
    (eA : A' ≃ A) : ProjectiveMeasurement X' A' 𝒜 where
  M x' a' := P.M (eX x') (eA a')
  selfAdjoint x' a' := P.selfAdjoint _ _
  projective x' a' := P.projective _ _
  normalized x' := by rw [eA.sum_comp fun a => P.M (eX x') a]; exact P.normalized _

@[simp] theorem reindex_M {X' A' : Type*} [Fintype A'] (P : ProjectiveMeasurement X A 𝒜)
    (eX : X' → X) (eA : A' ≃ A) (x' : X') (a' : A') :
    (P.reindex eX eA).M x' a' = P.M (eX x') (eA a') := rfl

/-- Extend the answer alphabet along an embedding, with the zero operator on the new
answers. -/
noncomputable def extend {A' : Type*} [Fintype A'] (P : ProjectiveMeasurement X A 𝒜)
    (ι : A ↪ A') :
    ProjectiveMeasurement X A' 𝒜 where
  M x a' := Function.extend ι (P.M x) 0 a'
  selfAdjoint x a' := by
    by_cases h : ∃ a, ι a = a'
    · obtain ⟨a, rfl⟩ := h
      rw [ι.injective.extend_apply]
      exact P.selfAdjoint x a
    · rw [Function.extend_apply' _ _ _ h]
      simp
  projective x a' := by
    by_cases h : ∃ a, ι a = a'
    · obtain ⟨a, rfl⟩ := h
      rw [ι.injective.extend_apply]
      exact P.projective x a
    · rw [Function.extend_apply' _ _ _ h]
      simp
  normalized x := by
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map ι)) ?_, Finset.sum_map]
    · simp only [ι.injective.extend_apply]
      exact P.normalized x
    · intro a' _ ha'
      rw [Function.extend_apply' _ _ _ fun ⟨a, ha⟩ => ha' (Finset.mem_map.2 ⟨a, Finset.mem_univ a, ha⟩)]
      rfl

@[simp] theorem extend_M_apply {A' : Type*} [Fintype A'] (P : ProjectiveMeasurement X A 𝒜)
    (ι : A ↪ A') (x : X) (a : A) : (P.extend ι).M x (ι a) = P.M x a :=
  ι.injective.extend_apply _ _ a

theorem extend_M_of_not_mem {A' : Type*} [Fintype A'] (P : ProjectiveMeasurement X A 𝒜)
    (ι : A ↪ A') (x : X) {a' : A'} (h : ¬∃ a, ι a = a') : (P.extend ι).M x a' = 0 :=
  Function.extend_apply' _ _ _ h

/-- The outcomes of a projective measurement on `ℂ^n` are mutually orthogonal:
`M x a * M x b = 0` for `a ≠ b`. -/
theorem mul_eq_zero_of_ne {n : Type*} [Fintype n] [DecidableEq n]
    (P : ProjectiveMeasurement X A (Matrix n n ℂ)) (x : X) {a b : A} (hab : a ≠ b) :
    P.M x a * P.M x b = 0 := by
  classical
  -- `M a = ∑ c, M a * M c * M a`, and the term `c = a` is `M a` itself
  have hsum : ∑ c ∈ Finset.univ.erase a, P.M x a * P.M x c * P.M x a = 0 := by
    have h1 : P.M x a = ∑ c, P.M x a * P.M x c * P.M x a := by
      rw [← Finset.sum_mul, ← Finset.mul_sum, P.normalized, mul_one, P.projective]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a), P.projective, P.projective] at h1
    exact (add_eq_left.1 h1.symm)
  -- each term is `(M c * M a)ᴴ * (M c * M a)`, positive semidefinite
  have hterm : ∀ c, P.M x a * P.M x c * P.M x a = (P.M x c * P.M x a)ᴴ * (P.M x c * P.M x a) := by
    intro c
    rw [conjTranspose_mul, ← star_eq_conjTranspose, ← star_eq_conjTranspose, P.selfAdjoint,
      P.selfAdjoint, mul_assoc, mul_assoc, ← mul_assoc (P.M x c), P.projective]
  have htr : ∀ c ∈ Finset.univ.erase a, (P.M x a * P.M x c * P.M x a).trace = 0 := by
    have hnn : ∀ c ∈ Finset.univ.erase a, 0 ≤ (P.M x a * P.M x c * P.M x a).trace := by
      intro c _
      rw [hterm]
      exact (posSemidef_conjTranspose_mul_self _).trace_nonneg
    have := congrArg Matrix.trace hsum
    rw [trace_sum, trace_zero] at this
    exact (Finset.sum_eq_zero_iff_of_nonneg hnn).1 this
  have hba : P.M x b * P.M x a = 0 := by
    have h := htr b (Finset.mem_erase.2 ⟨Ne.symm hab, Finset.mem_univ b⟩)
    rw [hterm] at h
    exact trace_conjTranspose_mul_self_eq_zero_iff.1 h
  have : P.M x a * P.M x b = (P.M x b * P.M x a)ᴴ := by
    rw [conjTranspose_mul, ← star_eq_conjTranspose, ← star_eq_conjTranspose, P.selfAdjoint,
      P.selfAdjoint]
  rw [this, hba, conjTranspose_zero]

/-- Merge the outcomes of a projective measurement along a map `r` of the answers: the
outcome `a` is the sum of the outcomes `a'` with `r a' = a`. -/
def merge {A' : Type*} [Fintype A'] [DecidableEq A] {n : Type*} [Fintype n] [DecidableEq n]
    (P : ProjectiveMeasurement X A' (Matrix n n ℂ)) (r : A' → A) :
    ProjectiveMeasurement X A (Matrix n n ℂ) where
  M x a := ∑ a' ∈ Finset.univ.filter (fun a' => r a' = a), P.M x a'
  selfAdjoint x a := by
    rw [star_sum]
    exact Finset.sum_congr rfl fun a' _ => P.selfAdjoint x a'
  projective x a := by
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun a' ha' => ?_
    rw [Finset.sum_eq_single a' (fun b' _ hb' => P.mul_eq_zero_of_ne x (Ne.symm hb'))
      (fun h => absurd ha' h)]
    exact P.projective x a'
  normalized x := by
    rw [Finset.sum_fiberwise]
    exact P.normalized x

@[simp] theorem merge_M {A' : Type*} [Fintype A'] [DecidableEq A] {n : Type*} [Fintype n]
    [DecidableEq n] (P : ProjectiveMeasurement X A' (Matrix n n ℂ)) (r : A' → A) (x : X)
    (a : A) : (P.merge r).M x a = ∑ a' ∈ Finset.univ.filter (fun a' => r a' = a), P.M x a' :=
  rfl

end ProjectiveMeasurement

variable {X Y A B : Type*} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]

/-! ## Tensor-product strategies -/

namespace TensorProductStrategy

variable {G : Game X Y A B}

/-- The same data, as a strategy for another game on the same alphabets. -/
def copy (S : TensorProductStrategy G) (G' : Game X Y A B) : TensorProductStrategy G' :=
  ⟨S.dA, S.dB, S.ψ, S.ψ_unit, S.PA, S.PB⟩

/-- Accepting more answer tuples raises the value of a strategy. -/
theorem value_copy_le (S : TensorProductStrategy G) (G' : Game X Y A B)
    (hμ : ∀ x y, G'.μ x y = G.μ x y)
    (hD : ∀ x y a b, G.D x y a b = true → G'.D x y a b = true) :
    S.value ≤ (S.copy G').value := by
  unfold value
  refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ =>
    Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
  rw [hμ]
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (G.μ_nonneg x y))
    (S.re_dotProduct_nonneg x y a b)
  cases h : G.D x y a b with
  | false => by_cases h' : G'.D x y a b = true <;> simp [h']
  | true => rw [hD x y a b h]

/-- Play `S` on `G'` through relabelings of the questions (any maps) and of the answers
(equivalences). -/
def relabel {X' Y' A' B' : Type*} [Fintype X'] [Fintype Y'] [Fintype A'] [Fintype B']
    (S : TensorProductStrategy G) (G' : Game X' Y' A' B') (eX : X' → X) (eY : Y' → Y)
    (eA : A' ≃ A) (eB : B' ≃ B) : TensorProductStrategy G' :=
  ⟨S.dA, S.dB, S.ψ, S.ψ_unit, S.PA.reindex eX eA, S.PB.reindex eY eB⟩

/-- Relabeling along equivalences with matching distribution and decision predicate
preserves the value. -/
theorem value_relabel {X' Y' A' B' : Type*} [Fintype X'] [Fintype Y'] [Fintype A'] [Fintype B']
    (S : TensorProductStrategy G) (G' : Game X' Y' A' B') (eX : X' ≃ X) (eY : Y' ≃ Y)
    (eA : A' ≃ A) (eB : B' ≃ B)
    (hμ : ∀ x' y', G'.μ x' y' = G.μ (eX x') (eY y'))
    (hD : ∀ x' y' a' b', G'.D x' y' a' b' = G.D (eX x') (eY y') (eA a') (eB b')) :
    (S.relabel G' eX eY eA eB).value = S.value := by
  unfold value
  show (∑ x', ∑ y', ∑ a', ∑ b', G'.μ x' y' * (if G'.D x' y' a' b' then 1 else 0) *
      (star S.ψ ⬝ᵥ ((S.PA.M (eX x') (eA a') ⊗ₖ S.PB.M (eY y') (eB b')) *ᵥ S.ψ)).re) =
    ∑ x, ∑ y, ∑ a, ∑ b, G.μ x y * (if G.D x y a b then 1 else 0) *
      (star S.ψ ⬝ᵥ ((S.PA.M x a ⊗ₖ S.PB.M y b) *ᵥ S.ψ)).re
  symm
  refine Fintype.sum_equiv eX.symm _ _ fun x => Fintype.sum_equiv eY.symm _ _ fun y =>
    Fintype.sum_equiv eA.symm _ _ fun a => Fintype.sum_equiv eB.symm _ _ fun b => ?_
  rw [hμ, hD, eX.apply_symm_apply, eY.apply_symm_apply, eA.apply_symm_apply,
    eB.apply_symm_apply]

/-- Extend the answer alphabets along embeddings, with zero operators on the new answers. -/
noncomputable def extendAnswers {A' B' : Type*} [Fintype A'] [Fintype B'] (S : TensorProductStrategy G)
    (G' : Game X Y A' B') (ιA : A ↪ A') (ιB : B ↪ B') : TensorProductStrategy G' :=
  ⟨S.dA, S.dB, S.ψ, S.ψ_unit, S.PA.extend ιA, S.PB.extend ιB⟩

/-- Zero extension preserves the value, whatever the decision predicate does on the new
answers: their terms vanish. -/
theorem value_extendAnswers {A' B' : Type*} [Fintype A'] [Fintype B']
    (S : TensorProductStrategy G) (G' : Game X Y A' B') (ιA : A ↪ A') (ιB : B ↪ B')
    (hμ : ∀ x y, G'.μ x y = G.μ x y)
    (hD : ∀ x y a b, G'.D x y (ιA a) (ιB b) = G.D x y a b) :
    (S.extendAnswers G' ιA ιB).value = S.value := by
  unfold value
  show (∑ x, ∑ y, ∑ a', ∑ b', G'.μ x y * (if G'.D x y a' b' then 1 else 0) *
      (star S.ψ ⬝ᵥ (((S.PA.extend ιA).M x a' ⊗ₖ (S.PB.extend ιB).M y b') *ᵥ S.ψ)).re) =
    ∑ x, ∑ y, ∑ a, ∑ b, G.μ x y * (if G.D x y a b then 1 else 0) *
      (star S.ψ ⬝ᵥ ((S.PA.M x a ⊗ₖ S.PB.M y b) *ᵥ S.ψ)).re
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  -- restrict the outer answer sum to the range of `ιA`
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map ιA)) ?_, Finset.sum_map]
  swap
  · intro a' _ ha'
    have h0 : (S.PA.extend ιA).M x a' = 0 :=
      S.PA.extend_M_of_not_mem ιA x fun ⟨a, ha⟩ => ha' (Finset.mem_map.2 ⟨a, Finset.mem_univ a, ha⟩)
    simp [h0, Matrix.zero_mulVec]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map ιB)) ?_, Finset.sum_map]
  swap
  · intro b' _ hb'
    have h0 : (S.PB.extend ιB).M y b' = 0 :=
      S.PB.extend_M_of_not_mem ιB y fun ⟨b, hb⟩ => hb' (Finset.mem_map.2 ⟨b, Finset.mem_univ b, hb⟩)
    simp [h0, Matrix.zero_mulVec]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [ProjectiveMeasurement.extend_M_apply]
  rw [hμ, hD]

/-- Merge the answers along maps back to smaller alphabets. -/
def mergeAnswers {A' B' : Type*} [Fintype A'] [Fintype B'] [DecidableEq A] [DecidableEq B]
    {G' : Game X Y A' B'} (S' : TensorProductStrategy G') (G : Game X Y A B) (rA : A' → A)
    (rB : B' → B) : TensorProductStrategy G :=
  ⟨S'.dA, S'.dB, S'.ψ, S'.ψ_unit, S'.PA.merge rA, S'.PB.merge rB⟩

/-- Merging can only raise the value, when every accepted tuple of the large game is
accepted after merging. -/
theorem value_le_mergeAnswers {A' B' : Type*} [Fintype A'] [Fintype B'] [DecidableEq A]
    [DecidableEq B] {G' : Game X Y A' B'} (S' : TensorProductStrategy G') (G : Game X Y A B)
    (rA : A' → A) (rB : B' → B) (hμ : ∀ x y, G.μ x y = G'.μ x y)
    (hD : ∀ x y a' b', G'.D x y a' b' = true → G.D x y (rA a') (rB b') = true) :
    S'.value ≤ (S'.mergeAnswers G rA rB).value := by
  unfold value
  refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
  set w : A' → B' → ℝ :=
    fun a' b' => (star S'.ψ ⬝ᵥ ((S'.PA.M x a' ⊗ₖ S'.PB.M y b') *ᵥ S'.ψ)).re with hw
  have hw0 : ∀ a' b', 0 ≤ w a' b' := fun a' b' => S'.re_dotProduct_nonneg x y a' b'
  -- the merged Born-rule weight of `(a, b)` is the sum of the weights over the fibers
  have hbil : ∀ a b, (star S'.ψ ⬝ᵥ (((S'.PA.merge rA).M x a ⊗ₖ (S'.PB.merge rB).M y b) *ᵥ
      S'.ψ)).re = ∑ a' ∈ Finset.univ.filter (fun a' => rA a' = a),
        ∑ b' ∈ Finset.univ.filter (fun b' => rB b' = b), w a' b' := by
    intro a b
    have hsplit : (S'.PA.merge rA).M x a ⊗ₖ (S'.PB.merge rB).M y b =
        ∑ a' ∈ Finset.univ.filter (fun a' => rA a' = a),
          ∑ b' ∈ Finset.univ.filter (fun b' => rB b' = b), S'.PA.M x a' ⊗ₖ S'.PB.M y b' := by
      ext p q
      simp only [ProjectiveMeasurement.merge_M, Matrix.sum_apply, kroneckerMap_apply,
        Finset.sum_mul_sum]
    rw [hsplit, Matrix.sum_mulVec, dotProduct_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun a' _ => ?_
    rw [Matrix.sum_mulVec, dotProduct_sum, Complex.re_sum]
  show ∑ a', ∑ b', G'.μ x y * (if G'.D x y a' b' then 1 else 0) * w a' b' ≤
    ∑ a, ∑ b, G.μ x y * (if G.D x y a b then 1 else 0) *
      (star S'.ψ ⬝ᵥ (((S'.PA.merge rA).M x a ⊗ₖ (S'.PB.merge rB).M y b) *ᵥ S'.ψ)).re
  simp_rw [hbil]
  calc ∑ a', ∑ b', G'.μ x y * (if G'.D x y a' b' then 1 else 0) * w a' b'
      ≤ ∑ a', ∑ b', G.μ x y * (if G.D x y (rA a') (rB b') then 1 else 0) * w a' b' := by
        refine Finset.sum_le_sum fun a' _ => Finset.sum_le_sum fun b' _ => ?_
        rw [hμ]
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (G'.μ_nonneg x y))
          (hw0 a' b')
        cases h : G'.D x y a' b' with
        | false => by_cases h' : G.D x y (rA a') (rB b') = true <;> simp [h']
        | true => rw [hD x y a' b' h]
    _ = ∑ a, ∑ a' ∈ Finset.univ.filter (fun a' => rA a' = a), ∑ b,
          ∑ b' ∈ Finset.univ.filter (fun b' => rB b' = b),
            G.μ x y * (if G.D x y (rA a') (rB b') then 1 else 0) * w a' b' := by
        rw [Finset.sum_fiberwise Finset.univ rA]
        refine Finset.sum_congr rfl fun a' _ => ?_
        rw [Finset.sum_fiberwise Finset.univ rB]
    _ = ∑ a, ∑ a' ∈ Finset.univ.filter (fun a' => rA a' = a), ∑ b,
          ∑ b' ∈ Finset.univ.filter (fun b' => rB b' = b),
            G.μ x y * (if G.D x y a b then 1 else 0) * w a' b' := by
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun a' ha' =>
          Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun b' hb' => ?_
        rw [(Finset.mem_filter.1 ha').2, (Finset.mem_filter.1 hb').2]
    _ = ∑ a, ∑ b, G.μ x y * (if G.D x y a b then 1 else 0) *
          ∑ a' ∈ Finset.univ.filter (fun a' => rA a' = a),
            ∑ b' ∈ Finset.univ.filter (fun b' => rB b' = b), w a' b' := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a' _ => ?_
        rw [Finset.mul_sum]

end TensorProductStrategy

/-! ## The quantum value under transport -/

/-- The quantum value is at most one. -/
theorem quantumValue_le_one (G : Game X Y A B) : quantumValue G ≤ 1 :=
  Real.iSup_le (fun S => S.value_le_one) zero_le_one

/-- Games related by equivalences of their alphabets, with matching distribution and
decision predicate, have the same quantum value. -/
theorem quantumValue_eq_of_equiv {X' Y' A' B' : Type*} [Fintype X'] [Fintype Y'] [Fintype A']
    [Fintype B'] (G : Game X Y A B) (G' : Game X' Y' A' B') (eX : X' ≃ X) (eY : Y' ≃ Y)
    (eA : A' ≃ A) (eB : B' ≃ B)
    (hμ : ∀ x' y', G'.μ x' y' = G.μ (eX x') (eY y'))
    (hD : ∀ x' y' a' b', G'.D x' y' a' b' = G.D (eX x') (eY y') (eA a') (eB b')) :
    quantumValue G' = quantumValue G := by
  apply le_antisymm
  · refine Real.iSup_le (fun S' => ?_) (quantumValue_nonneg _)
    have h := le_ciSup (TensorProductStrategy.bddAbove_range_value G)
      (S'.relabel G eX.symm eY.symm eA.symm eB.symm)
    rwa [S'.value_relabel G eX.symm eY.symm eA.symm eB.symm (fun x y => by simp [hμ])
      (fun x y a b => by simp [hD])] at h
  · refine Real.iSup_le (fun S => ?_) (quantumValue_nonneg _)
    have h := le_ciSup (TensorProductStrategy.bddAbove_range_value G')
      (S.relabel G' eX eY eA eB)
    rwa [S.value_relabel G' eX eY eA eB hμ hD] at h

/-- Accepting more answer tuples, on the same alphabets and distribution, raises the quantum
value. -/
theorem quantumValue_mono (G G' : Game X Y A B) (hμ : ∀ x y, G'.μ x y = G.μ x y)
    (hD : ∀ x y a b, G.D x y a b = true → G'.D x y a b = true) :
    quantumValue G ≤ quantumValue G' := by
  refine Real.iSup_le (fun S => ?_) (quantumValue_nonneg _)
  exact (S.value_copy_le G' hμ hD).trans
    (le_ciSup (TensorProductStrategy.bddAbove_range_value G') (S.copy G'))

/-- A game whose decision predicate rejects everything has quantum value `0`. -/
theorem quantumValue_eq_zero_of_reject (G : Game X Y A B) (hD : ∀ x y a b, G.D x y a b = false) :
    quantumValue G = 0 := by
  refine le_antisymm (Real.iSup_le (fun S => ?_) le_rfl) (quantumValue_nonneg G)
  unfold TensorProductStrategy.value
  simp [hD]

/-- Enlarging the answer alphabets by always-rejected answers does not change the quantum
value. `G'` on `A' × B'` accepts `(ιA a, ιB b)` exactly when `G` accepts `(a, b)`, and accepts
nothing off the ranges of the embeddings. -/
theorem quantumValue_extendAnswers {A' B' : Type*} [Fintype A'] [Fintype B'] [DecidableEq A]
    [DecidableEq B] [Nonempty A] [Nonempty B] (G : Game X Y A B) (G' : Game X Y A' B')
    (ιA : A ↪ A') (ιB : B ↪ B') (hμ : ∀ x y, G'.μ x y = G.μ x y)
    (hD : ∀ x y a b, G'.D x y (ιA a) (ιB b) = G.D x y a b)
    (hD' : ∀ x y a' b', G'.D x y a' b' = true → (∃ a, ιA a = a') ∧ (∃ b, ιB b = b')) :
    quantumValue G' = quantumValue G := by
  apply le_antisymm
  · refine Real.iSup_le (fun S' => ?_) (quantumValue_nonneg _)
    refine (S'.value_le_mergeAnswers G (Function.invFun ιA) (Function.invFun ιB)
      (fun x y => (hμ x y).symm) ?_).trans
      (le_ciSup (TensorProductStrategy.bddAbove_range_value G) _)
    intro x y a' b' h
    obtain ⟨⟨a, rfl⟩, ⟨b, rfl⟩⟩ := hD' x y a' b' h
    rw [Function.leftInverse_invFun ιA.injective, Function.leftInverse_invFun ιB.injective,
      ← hD]
    exact h
  · refine Real.iSup_le (fun S => ?_) (quantumValue_nonneg _)
    rw [← S.value_extendAnswers G' ιA ιB hμ hD]
    exact le_ciSup (TensorProductStrategy.bddAbove_range_value G') _

/-! ## Synchronous strategies -/

namespace SyncStrategy

variable [DecidableEq A] {G : SynchronousGame X A}

/-- The same data, as a strategy for another synchronous game on the same alphabets. -/
def copy (S : SyncStrategy G) (G' : SynchronousGame X A) : SyncStrategy G' :=
  ⟨S.d, S.d_pos, S.P⟩

theorem value_copy (S : SyncStrategy G) (G' : SynchronousGame X A)
    (hμ : ∀ x y, G'.μ x y = G.μ x y) (hD : ∀ x y a b, G'.D x y a b = G.D x y a b) :
    (S.copy G').value = S.value := by
  rw [value_eq, value_eq]
  show (∑ x, ∑ y, ∑ a, ∑ b, G'.μ x y * (if G'.D x y a b then 1 else 0) *
      ((S.P.M x a * S.P.M y b).trace.re / (S.d : ℝ))) =
    ∑ x, ∑ y, ∑ a, ∑ b, G.μ x y * (if G.D x y a b then 1 else 0) *
      ((S.P.M x a * S.P.M y b).trace.re / (S.d : ℝ))
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
    Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [hμ, hD]

theorem isPCC_copy {S : SyncStrategy G} (hS : S.IsPCC) (G' : SynchronousGame X A)
    (hμ : ∀ x y, G'.μ x y = G.μ x y) : (S.copy G').IsPCC :=
  fun x y hxy a b => hS x y (by rwa [hμ] at hxy) a b

/-- Extend the answer alphabet along an embedding, with zero operators on the new answers. -/
noncomputable def extend {A' : Type*} [Fintype A'] [DecidableEq A'] (S : SyncStrategy G)
    (G' : SynchronousGame X A') (ι : A ↪ A') : SyncStrategy G' :=
  ⟨S.d, S.d_pos, S.P.extend ι⟩

/-- Zero extension preserves the value of a synchronous strategy. -/
theorem value_extend {A' : Type*} [Fintype A'] [DecidableEq A'] (S : SyncStrategy G)
    (G' : SynchronousGame X A') (ι : A ↪ A') (hμ : ∀ x y, G'.μ x y = G.μ x y)
    (hD : ∀ x y a b, G'.D x y (ι a) (ι b) = G.D x y a b) :
    (S.extend G' ι).value = S.value := by
  rw [value_eq, value_eq]
  show (∑ x, ∑ y, ∑ a', ∑ b', G'.μ x y * (if G'.D x y a' b' then 1 else 0) *
      (((S.P.extend ι).M x a' * (S.P.extend ι).M y b').trace.re / (S.d : ℝ))) =
    ∑ x, ∑ y, ∑ a, ∑ b, G.μ x y * (if G.D x y a b then 1 else 0) *
      ((S.P.M x a * S.P.M y b).trace.re / (S.d : ℝ))
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map ι)) ?_, Finset.sum_map]
  swap
  · intro a' _ ha'
    have h0 : (S.P.extend ι).M x a' = 0 :=
      S.P.extend_M_of_not_mem ι x fun ⟨a, ha⟩ => ha' (Finset.mem_map.2 ⟨a, Finset.mem_univ a, ha⟩)
    simp [h0]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map ι)) ?_, Finset.sum_map]
  swap
  · intro b' _ hb'
    have h0 : (S.P.extend ι).M y b' = 0 :=
      S.P.extend_M_of_not_mem ι y fun ⟨b, hb⟩ => hb' (Finset.mem_map.2 ⟨b, Finset.mem_univ b, hb⟩)
    simp [h0]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [ProjectiveMeasurement.extend_M_apply]
  rw [hμ, hD]

/-- Zero extension preserves the PCC property. -/
theorem isPCC_extend {A' : Type*} [Fintype A'] [DecidableEq A'] {S : SyncStrategy G}
    (hS : S.IsPCC) (G' : SynchronousGame X A') (ι : A ↪ A')
    (hμ : ∀ x y, G'.μ x y = G.μ x y) : (S.extend G' ι).IsPCC := by
  intro x y hxy a' b'
  rw [hμ] at hxy
  show (S.P.extend ι).M x a' * (S.P.extend ι).M y b' = (S.P.extend ι).M y b' * (S.P.extend ι).M x a'
  by_cases ha : ∃ a, ι a = a'
  · obtain ⟨a, rfl⟩ := ha
    by_cases hb : ∃ b, ι b = b'
    · obtain ⟨b, rfl⟩ := hb
      simp only [ProjectiveMeasurement.extend_M_apply]
      exact hS x y hxy a b
    · rw [S.P.extend_M_of_not_mem ι y hb, mul_zero, zero_mul]
  · rw [S.P.extend_M_of_not_mem ι x ha, mul_zero, zero_mul]

/-- Play `S` on `G'` through relabelings of the questions (any map) and of the answers
(an equivalence). The synchronous counterpart of `TensorProductStrategy.relabel`. -/
def relabel {X' A' : Type*} [Fintype X'] [Fintype A'] [DecidableEq A'] (S : SyncStrategy G)
    (G' : SynchronousGame X' A') (eX : X' → X) (eA : A' ≃ A) : SyncStrategy G' :=
  ⟨S.d, S.d_pos, S.P.reindex eX eA⟩

@[simp] theorem relabel_d {X' A' : Type*} [Fintype X'] [Fintype A'] [DecidableEq A']
    (S : SyncStrategy G) (G' : SynchronousGame X' A') (eX : X' → X) (eA : A' ≃ A) :
    (S.relabel G' eX eA).d = S.d := rfl

@[simp] theorem relabel_P_M {X' A' : Type*} [Fintype X'] [Fintype A'] [DecidableEq A']
    (S : SyncStrategy G) (G' : SynchronousGame X' A') (eX : X' → X) (eA : A' ≃ A)
    (x' : X') (a' : A') : (S.relabel G' eX eA).P.M x' a' = S.P.M (eX x') (eA a') := rfl

/-- Relabeling along equivalences with matching distribution and decision predicate
preserves the value. -/
theorem value_relabel {X' A' : Type*} [Fintype X'] [Fintype A'] [DecidableEq A']
    (S : SyncStrategy G) (G' : SynchronousGame X' A') (eX : X' ≃ X) (eA : A' ≃ A)
    (hμ : ∀ x' y', G'.μ x' y' = G.μ (eX x') (eX y'))
    (hD : ∀ x' y' a' b', G'.D x' y' a' b' = G.D (eX x') (eX y') (eA a') (eA b')) :
    (S.relabel G' eX eA).value = S.value := by
  rw [value_eq, value_eq]
  show (∑ x', ∑ y', ∑ a', ∑ b', G'.μ x' y' * (if G'.D x' y' a' b' then 1 else 0) *
      ((S.P.M (eX x') (eA a') * S.P.M (eX y') (eA b')).trace.re / (S.d : ℝ))) =
    ∑ x, ∑ y, ∑ a, ∑ b, G.μ x y * (if G.D x y a b then 1 else 0) *
      ((S.P.M x a * S.P.M y b).trace.re / (S.d : ℝ))
  symm
  refine Fintype.sum_equiv eX.symm _ _ fun x => Fintype.sum_equiv eX.symm _ _ fun y =>
    Fintype.sum_equiv eA.symm _ _ fun a => Fintype.sum_equiv eA.symm _ _ fun b => ?_
  simp only [hμ, hD, Equiv.apply_symm_apply]

/-- Relabeling preserves the PCC property: the operators of the relabeled strategy are
operators of the original one, at question pairs that keep their weight. -/
theorem isPCC_relabel {X' A' : Type*} [Fintype X'] [Fintype A'] [DecidableEq A']
    {S : SyncStrategy G} (hS : S.IsPCC) (G' : SynchronousGame X' A') (eX : X' → X)
    (eA : A' ≃ A) (hμ : ∀ x' y', G'.μ x' y' = G.μ (eX x') (eX y')) :
    (S.relabel G' eX eA).IsPCC := by
  intro x' y' hxy a' b'
  rw [hμ] at hxy
  exact hS _ _ hxy _ _

/-- The values of synchronous strategies are bounded above (by one). -/
theorem bddAbove_range_value (G : SynchronousGame X A) :
    BddAbove (Set.range fun S : SyncStrategy G => S.value) := by
  refine ⟨1, ?_⟩
  rintro r ⟨S, rfl⟩
  exact S.value_le_one

/-- The constant strategy: one-dimensional, always answering `a₀`. -/
def const (G : SynchronousGame X A) (a₀ : A) : SyncStrategy G where
  d := 1
  d_pos := Nat.one_pos
  P :=
    { M := fun _ a => if a = a₀ then 1 else 0
      selfAdjoint := fun _ a => by split_ifs <;> simp
      projective := fun _ a => by split_ifs <;> simp
      normalized := fun _ => by simp [Finset.sum_ite_eq'] }

/-- The constant strategy is PCC. -/
theorem isPCC_const (G : SynchronousGame X A) (a₀ : A) : (const G a₀).IsPCC := by
  intro x y _ a b
  show (if a = a₀ then (1 : Matrix (Fin (const G a₀).d) (Fin (const G a₀).d) ℂ) else 0) *
      (if b = a₀ then 1 else 0) = (if b = a₀ then 1 else 0) * (if a = a₀ then 1 else 0)
  split_ifs <;> first | exact Commute.one_left _ | exact Commute.zero_left _

/-- The value of the constant strategy is the acceptance mass of the answer pair `(a₀, a₀)`. -/
theorem value_const (G : SynchronousGame X A) (a₀ : A) :
    (const G a₀).value = ∑ x, ∑ y, G.μ x y * (if G.D x y a₀ a₀ then 1 else 0) := by
  rw [value_eq]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  have hM : ∀ a b, ((const G a₀).P.M x a * (const G a₀).P.M y b).trace.re /
      ((const G a₀).d : ℝ) = if a = a₀ ∧ b = a₀ then 1 else 0 := by
    intro a b
    show ((if a = a₀ then (1 : Matrix (Fin (const G a₀).d) (Fin (const G a₀).d) ℂ) else 0) *
      (if b = a₀ then 1 else 0)).trace.re / ((const G a₀).d : ℝ) = _
    have hd : ((const G a₀).d : ℝ) = 1 := by simp [const]
    have h11 : (1 : Matrix (Fin (const G a₀).d) (Fin (const G a₀).d) ℂ) * 1 = 1 := mul_one 1
    have h10 : (1 : Matrix (Fin (const G a₀).d) (Fin (const G a₀).d) ℂ) * 0 = 0 := mul_zero 1
    have h01 : (0 : Matrix (Fin (const G a₀).d) (Fin (const G a₀).d) ℂ) * 1 = 0 := zero_mul 1
    have h00 : (0 : Matrix (Fin (const G a₀).d) (Fin (const G a₀).d) ℂ) * 0 = 0 := mul_zero 0
    have htr : (1 : Matrix (Fin (const G a₀).d) (Fin (const G a₀).d) ℂ).trace = 1 := by
      rw [Matrix.trace_one, Fintype.card_fin]
      simp [const]
    split_ifs <;> simp_all
  simp_rw [hM]
  simp [Finset.sum_ite_eq', ite_and]

end SyncStrategy

/-! ## The synchronous value under transport -/

/-- The synchronous value is nonnegative. -/
theorem syncValue_nonneg [DecidableEq A] (G : SynchronousGame X A) : 0 ≤ syncValue G :=
  Real.iSup_nonneg fun S => S.value_nonneg

/-- The synchronous value is at most one. -/
theorem syncValue_le_one [DecidableEq A] (G : SynchronousGame X A) : syncValue G ≤ 1 :=
  Real.iSup_le (fun S => S.value_le_one) zero_le_one

/-- Synchronous games related by equivalences of their alphabets, with matching distribution
and decision predicate, have the same synchronous value. The synchronous counterpart of
`quantumValue_eq_of_equiv`, and what carries a perfect PCC strategy of a verifier's game to a
tabulation of it as a game description. -/
theorem syncValue_eq_of_equiv [DecidableEq A] {X' A' : Type*} [Fintype X'] [Fintype A']
    [DecidableEq A'] (G : SynchronousGame X A) (G' : SynchronousGame X' A') (eX : X' ≃ X)
    (eA : A' ≃ A)
    (hμ : ∀ x' y', G'.μ x' y' = G.μ (eX x') (eX y'))
    (hD : ∀ x' y' a' b', G'.D x' y' a' b' = G.D (eX x') (eX y') (eA a') (eA b')) :
    syncValue G' = syncValue G := by
  apply le_antisymm
  · refine Real.iSup_le (fun S' => ?_) (syncValue_nonneg _)
    have h := le_ciSup (SyncStrategy.bddAbove_range_value G) (S'.relabel G eX.symm eA.symm)
    rwa [S'.value_relabel G eX.symm eA.symm (fun x y => by simp [hμ])
      (fun x y a b => by simp [hD])] at h
  · refine Real.iSup_le (fun S => ?_) (syncValue_nonneg _)
    have h := le_ciSup (SyncStrategy.bddAbove_range_value G') (S.relabel G' eX eA)
    rwa [S.value_relabel G' eX eA hμ hD] at h

end MIPRE

end

/- MIPRE.Foundations.GameDescription -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/



section

/-!
# Game descriptions, read as games of the foundations

`HaltingGameValue.GameData` (blueprint `def:game-description`) is the codable, first-order
description of a synchronous game, and `HaltingGameValue.GameData.toGame` interprets it in the
self-contained vocabulary of `MIPRE.HaltingGameValue`. The foundations
(`MIPRE.Foundations.Games`) have their own `MIPRE.SynchronousGame` and `MIPRE.Game`, with the
same fields; this file reads a description in that vocabulary, which is where the quantum value
`MIPRE.quantumValue` lives. The two structures agree field by field, so the two readings
`GameData.syncGame` and `GameData.game` are definitions, with nothing to prove about them.

The two *values* are a different matter: `HaltingGameValue.gameValue` and `MIPRE.syncValue` are
suprema over two parallel structures of synchronous strategies — `HaltingGameValue.SyncStrategy`
carries a question-indexed family of `POVM`s with a projectivity certificate, while
`MIPRE.SyncStrategy` carries a `MIPRE.ProjectiveMeasurement`. `GameData.toSyncStrategy` and
`GameData.ofSyncStrategy` repackage one as the other, in both directions and with the same
dimension and the same operators, so that

  `GameData.gameValue_eq_syncValue : gameValue g.toGame = MIPRE.syncValue g.syncGame`

identifies the two suprema. Both `MIPRE.SyncStrategy.value_eq` and
`HaltingGameValue.strategyValue` spell the value as
`∑ x y a b, μ x y ⬝ [D x y a b] ⬝ Tr(M^x_a M^y_b).re / d`, so the two strategy values agree by
definitional unfolding.
-/

namespace HaltingGameValue.GameData

/-- The synchronous game described by `g`, as a `MIPRE.SynchronousGame`: the same distribution and
predicate as `toGame`. -/
noncomputable def syncGame (g : GameData) :
    MIPRE.SynchronousGame (Fin (g.nX + 1)) (Fin (g.nA + 1)) where
  μ := g.toGame.μ
  μ_nonneg := g.toGame.μ_nonneg
  μ_sum_one := g.toGame.μ_sum_one
  D := g.toGame.D
  synchronous := g.toGame.synchronous

/-- The game described by `g`, as a two-player game of the foundations. -/
noncomputable def game (g : GameData) :
    MIPRE.Game (Fin (g.nX + 1)) (Fin (g.nX + 1)) (Fin (g.nA + 1)) (Fin (g.nA + 1)) :=
  g.syncGame.toGame

theorem game_μ (g : GameData) (x y : Fin (g.nX + 1)) :
    g.game.μ x y = if g.totalWeight = 0 then (if x = 0 ∧ y = 0 then 1 else 0)
      else (g.questionWeight x.val y.val : ℝ) / (g.totalWeight : ℝ) := rfl

theorem game_D (g : GameData) (x y : Fin (g.nX + 1)) (a b : Fin (g.nA + 1)) :
    g.game.D x y a b =
      if x = y ∧ a ≠ b then false else decide ((x.val, y.val, a.val, b.val) ∈ g.acc) := rfl

@[simp] theorem syncGame_μ (g : GameData) (x y : Fin (g.nX + 1)) :
    g.syncGame.μ x y = g.toGame.μ x y := rfl

@[simp] theorem syncGame_D (g : GameData) (x y : Fin (g.nX + 1)) (a b : Fin (g.nA + 1)) :
    g.syncGame.D x y a b = g.toGame.D x y a b := rfl

/-! ## The two synchronous values

`HaltingGameValue.gameValue g.toGame` and `MIPRE.syncValue g.syncGame` are suprema of the same
quantity over two packagings of the same strategies; the two packagings are exhibited here and
the suprema identified.
-/

/-- A synchronous strategy in the self-contained vocabulary of `MIPRE.HaltingGameValue`, read as
a synchronous strategy of the foundations: the same dimension, and the POVM elements as the
operators of the projective measurement (self-adjointness and normalization are the POVM's own,
projectivity its certificate). -/
noncomputable def toSyncStrategy (g : GameData) (S : SyncStrategy g.toGame) :
    MIPRE.SyncStrategy g.syncGame where
  d := S.d
  d_pos := S.d_pos
  P :=
    { M := fun x a => ((S.povm x).mats a).val
      selfAdjoint := fun x a => selfAdjoint.mem_iff.mp ((S.povm x).mats a).property
      projective := S.projective
      normalized := fun x => by
        have h := congrArg Subtype.val (S.povm x).normalized
        rwa [AddSubmonoidClass.coe_finsetSum, selfAdjoint.val_one] at h }

/-- A synchronous strategy of the foundations, read in the self-contained vocabulary: the same
dimension, and the operators of the projective measurement as the POVM elements (positivity
follows from projectivity, `MIPRE.SyncStrategy.povm`). -/
noncomputable def ofSyncStrategy (g : GameData) (S : MIPRE.SyncStrategy g.syncGame) :
    SyncStrategy g.toGame where
  d := S.d
  d_pos := S.d_pos
  povm x :=
    { mats := (S.povm x).mats
      nonneg := (S.povm x).nonneg
      normalized := (S.povm x).normalized }
  projective x a := S.P.projective x a

theorem value_toSyncStrategy (g : GameData) (S : SyncStrategy g.toGame) :
    (g.toSyncStrategy S).value = strategyValue g.toGame S := by
  rw [MIPRE.SyncStrategy.value_eq]
  rfl

theorem strategyValue_ofSyncStrategy (g : GameData) (S : MIPRE.SyncStrategy g.syncGame) :
    strategyValue g.toGame (g.ofSyncStrategy S) = S.value := by
  rw [MIPRE.SyncStrategy.value_eq]
  rfl

theorem strategyValue_nonneg (g : GameData) (S : SyncStrategy g.toGame) :
    0 ≤ strategyValue g.toGame S := by
  rw [← value_toSyncStrategy]
  exact (g.toSyncStrategy S).value_nonneg

theorem strategyValue_le_one (g : GameData) (S : SyncStrategy g.toGame) :
    strategyValue g.toGame S ≤ 1 := by
  rw [← value_toSyncStrategy]
  exact (g.toSyncStrategy S).value_le_one

theorem bddAbove_range_strategyValue (g : GameData) :
    BddAbove (Set.range fun S : SyncStrategy g.toGame => strategyValue g.toGame S) := by
  refine ⟨1, ?_⟩
  rintro r ⟨S, rfl⟩
  exact g.strategyValue_le_one S

theorem gameValue_nonneg (g : GameData) : 0 ≤ gameValue g.toGame :=
  Real.iSup_nonneg fun S => g.strategyValue_nonneg S

/-- **The two synchronous values agree.** `HaltingGameValue.gameValue`, the value in which the
headline `HaltingGameValue.halting_reduces_to_gameValue` is stated, is `MIPRE.syncValue` of the
same description read in the foundations. -/
theorem gameValue_eq_syncValue (g : GameData) :
    gameValue g.toGame = MIPRE.syncValue g.syncGame := by
  apply le_antisymm
  · refine Real.iSup_le (fun S => ?_) (MIPRE.syncValue_nonneg _)
    rw [← g.value_toSyncStrategy S]
    exact le_ciSup (MIPRE.SyncStrategy.bddAbove_range_value _) (g.toSyncStrategy S)
  · refine Real.iSup_le (fun S => ?_) g.gameValue_nonneg
    rw [← g.strategyValue_ofSyncStrategy S]
    exact le_ciSup (g.bddAbove_range_strategyValue) (g.ofSyncStrategy S)

/-- The value of `HaltingGameValue` is dominated by the quantum value of the same description
(blueprint `lem:sync-le-valstar`), which is the direction soundness needs. -/
theorem gameValue_le_quantumValue (g : GameData) :
    gameValue g.toGame ≤ MIPRE.quantumValue g.game := by
  rw [g.gameValue_eq_syncValue]
  exact MIPRE.syncValue_le_quantumValue g.syncGame

end HaltingGameValue.GameData

end

/- MIPRE.Foundations.CL.Register -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/



section

/-!
# Register subspaces

The linear spaces of the conditionally linear machinery (blueprint `sec:ps-cl`, paper
`linear.tex`) are `V = F^ι` for a finite index type `ι`, and the subspaces that occur in it are
*register subspaces*: spans of subsets of the standard basis, hence determined by a set
`S : Finset ι` of coordinates (paper `preliminaries.tex`, "Register subspace"). This file fixes
the two pieces of vocabulary in which everything else is written.

* `MIPRE.CL.proj S : (ι → F) →ₗ[F] (ι → F)` is the coordinate projection onto `V_S` along the
  complementary register subspace `V_{Sᶜ}`: the paper's `x ↦ x^{V_S}`.
* `MIPRE.CL.RegLinear F S` is a linear map "on `V_S`", presented as an endomorphism `L` of the
  ambient space with `proj S ∘ L ∘ proj S = L`: it reads only the coordinates in `S` and writes
  only there. This is how the paper's `L₁ : V₁ → V₁` and `L_{k,u} : V_{k,u} → V_{k,u}` are
  handled, and it makes the paper's shorthand `x^{L} = L(x^{V_S})` literally `L x`
  (`RegLinear.apply_proj`).

Everything here is elementary; the point is to fix names and `simp` lemmas.
-/

namespace MIPRE.CL

variable {F : Type*} [Semiring F] {ι : Type*} [DecidableEq ι]

/-! ## Coordinate projections -/

/-- The coordinate projection onto the register subspace `V_S`: it keeps the coordinates in
`S` and zeroes the others (the paper's `x ↦ x^{V_S}`, the projection onto `V_S` parallel to
`V_{Sᶜ}`). -/
def proj (S : Finset ι) : (ι → F) →ₗ[F] (ι → F) where
  toFun x i := if i ∈ S then x i else 0
  map_add' x y := by ext i; by_cases h : i ∈ S <;> simp [h]
  map_smul' c x := by ext i; by_cases h : i ∈ S <;> simp [h]

@[simp] theorem proj_apply (S : Finset ι) (x : ι → F) (i : ι) :
    proj S x i = if i ∈ S then x i else 0 := rfl

theorem proj_apply_of_mem {S : Finset ι} {i : ι} (h : i ∈ S) (x : ι → F) :
    proj S x i = x i := by simp [h]

theorem proj_apply_of_not_mem {S : Finset ι} {i : ι} (h : i ∉ S) (x : ι → F) :
    proj S x i = 0 := by simp [h]

@[simp] theorem proj_proj (S T : Finset ι) (x : ι → F) : proj S (proj T x) = proj (S ∩ T) x := by
  ext i; by_cases hS : i ∈ S <;> by_cases hT : i ∈ T <;> simp [hS, hT]

theorem proj_proj_self (S : Finset ι) (x : ι → F) : proj S (proj S x) = proj S x := by simp

@[simp] theorem proj_empty (x : ι → F) : proj (∅ : Finset ι) x = 0 := by ext i; simp

@[simp] theorem proj_univ [Fintype ι] (x : ι → F) : proj (Finset.univ : Finset ι) x = x := by
  ext i; simp

theorem proj_proj_of_subset {S T : Finset ι} (h : S ⊆ T) (x : ι → F) :
    proj S (proj T x) = proj S x := by
  rw [proj_proj, Finset.inter_eq_left.mpr h]

theorem proj_proj_of_subset' {S T : Finset ι} (h : S ⊆ T) (x : ι → F) :
    proj T (proj S x) = proj S x := by
  rw [proj_proj, Finset.inter_eq_right.mpr h]

theorem proj_proj_of_disjoint {S T : Finset ι} (h : Disjoint S T) (x : ι → F) :
    proj S (proj T x) = 0 := by
  rw [proj_proj, Finset.disjoint_iff_inter_eq_empty.mp h, proj_empty]

theorem proj_add_proj_compl [Fintype ι] (S : Finset ι) (x : ι → F) :
    proj S x + proj Sᶜ x = x := by
  ext i; by_cases h : i ∈ S <;> simp [h]

theorem proj_union_of_disjoint {S T : Finset ι} (h : Disjoint S T) (x : ι → F) :
    proj (S ∪ T) x = proj S x + proj T x := by
  ext i
  by_cases hS : i ∈ S
  · have hT : i ∉ T := Finset.disjoint_left.mp h hS
    simp [hS, hT]
  · by_cases hT : i ∈ T <;> simp [hS, hT]

theorem proj_eq_self_iff {S : Finset ι} {x : ι → F} : proj S x = x ↔ ∀ i, i ∉ S → x i = 0 := by
  constructor
  · intro h i hi
    rw [← congrFun h i, proj_apply_of_not_mem hi]
  · intro h
    ext i
    by_cases hi : i ∈ S
    · simp [hi]
    · simp [hi, h i hi]

/-- The register subspace `V_S`, as a submodule: the vectors vanishing outside `S`. -/
def register (S : Finset ι) : Submodule F (ι → F) := LinearMap.range (proj S)

/-! ## Linear maps on a register subspace -/

variable (F) in
/-- A linear map on the register subspace `V_S`, presented as an endomorphism `L` of the
ambient space with `proj S ∘ L ∘ proj S = L`: it depends only on the coordinates in `S`, and its
values lie in `V_S`. This is the paper's `L₁ : V₁ → V₁`; the paper's shorthand
`x^{L₁} = L₁(x^{V₁})` is then just `L₁ x` (`RegLinear.apply_proj`). -/
structure RegLinear (S : Finset ι) where
  /-- The underlying endomorphism of the ambient space. -/
  toLinearMap : (ι → F) →ₗ[F] (ι → F)
  /-- `L = proj S ∘ L ∘ proj S`. -/
  proj_comp_proj' : ∀ x, proj S (toLinearMap (proj S x)) = toLinearMap x

namespace RegLinear

variable {S T : Finset ι}

instance : FunLike (RegLinear F S) (ι → F) (ι → F) where
  coe L := L.toLinearMap
  coe_injective L L' h := by
    obtain ⟨L, _⟩ := L
    obtain ⟨L', _⟩ := L'
    congr
    exact DFunLike.coe_injective h

instance : LinearMapClass (RegLinear F S) F (ι → F) (ι → F) where
  map_add L := L.toLinearMap.map_add
  map_smulₛₗ L := L.toLinearMap.map_smul

@[simp] theorem coe_toLinearMap (L : RegLinear F S) : ⇑L.toLinearMap = ⇑L := rfl

@[simp] theorem toLinearMap_apply (L : RegLinear F S) (x : ι → F) : L.toLinearMap x = L x := rfl

theorem proj_comp_proj (L : RegLinear F S) (x : ι → F) : proj S (L (proj S x)) = L x :=
  L.proj_comp_proj' x

/-- The values of `L` lie in `V_S`. -/
@[simp] theorem proj_apply (L : RegLinear F S) (x : ι → F) : proj S (L x) = L x := by
  conv_lhs => rw [← L.proj_comp_proj x]
  rw [proj_proj_self, L.proj_comp_proj]

/-- `L` reads only the coordinates in `S`: `L(x^{V_S}) = L x`. -/
@[simp] theorem apply_proj (L : RegLinear F S) (x : ι → F) : L (proj S x) = L x := by
  rw [← L.proj_comp_proj (proj S x), proj_proj_self, L.proj_comp_proj]

theorem apply_proj_of_subset (L : RegLinear F S) (h : S ⊆ T) (x : ι → F) :
    L (proj T x) = L x := by
  rw [← L.apply_proj (proj T x), proj_proj_of_subset h, L.apply_proj]

theorem proj_apply_of_subset (L : RegLinear F S) (h : S ⊆ T) (x : ι → F) :
    proj T (L x) = L x := by
  rw [← L.proj_apply x, proj_proj_of_subset' h, L.proj_apply]

theorem apply_proj_of_disjoint (L : RegLinear F S) (h : Disjoint S T) (x : ι → F) :
    L (proj T x) = 0 := by
  rw [← L.apply_proj (proj T x), proj_proj_of_disjoint h, map_zero]

theorem proj_apply_of_disjoint (L : RegLinear F S) (h : Disjoint T S) (x : ι → F) :
    proj T (L x) = 0 := by
  rw [← L.proj_apply x, proj_proj_of_disjoint h]

theorem apply_proj_compl [Fintype ι] (L : RegLinear F S) (x : ι → F) : L (proj Sᶜ x) = 0 :=
  L.apply_proj_of_disjoint disjoint_compl_right x

theorem proj_compl_apply [Fintype ι] (L : RegLinear F S) (x : ι → F) : proj Sᶜ (L x) = 0 :=
  L.proj_apply_of_disjoint disjoint_compl_left x

@[ext] theorem ext {L L' : RegLinear F S} (h : ∀ x, L x = L' x) : L = L' := DFunLike.ext L L' h

instance : Zero (RegLinear F S) := ⟨⟨0, fun _ => by simp⟩⟩

@[simp] theorem zero_apply (x : ι → F) : (0 : RegLinear F S) x = 0 := rfl

/-- The identity of `V_S`, which is `proj S` on the ambient space. -/
def id (S : Finset ι) : RegLinear F S := ⟨proj S, fun x => by simp⟩

@[simp] theorem id_apply (x : ι → F) : RegLinear.id (F := F) S x = proj S x := rfl

/-- Compress an endomorphism of the ambient space to a map on `V_S`: `proj S ∘ L ∘ proj S`. -/
def ofLinearMap (S : Finset ι) (L : (ι → F) →ₗ[F] (ι → F)) : RegLinear F S :=
  ⟨proj S ∘ₗ L ∘ₗ proj S, fun x => by simp⟩

@[simp] theorem ofLinearMap_apply (L : (ι → F) →ₗ[F] (ι → F)) (x : ι → F) :
    ofLinearMap S L x = proj S (L (proj S x)) := rfl

/-- A map on `V_S` is a map on `V_T` whenever `S ⊆ T`. -/
def castLE (h : S ⊆ T) (L : RegLinear F S) : RegLinear F T :=
  ⟨L.toLinearMap, fun x => by
    simp only [toLinearMap_apply, L.apply_proj_of_subset h, L.proj_apply_of_subset h]⟩

@[simp] theorem castLE_apply (h : S ⊆ T) (L : RegLinear F S) (x : ι → F) :
    L.castLE h x = L x := rfl

/-- The sum of a map on `V_S` and a map on `V_T`, as a map on `V_{S ∪ T}`: their direct sum
when `S` and `T` are disjoint. -/
def directSum (L : RegLinear F S) (M : RegLinear F T) : RegLinear F (S ∪ T) :=
  ⟨L.toLinearMap + M.toLinearMap, fun x => by
    simp only [LinearMap.add_apply, toLinearMap_apply, map_add,
      L.apply_proj_of_subset Finset.subset_union_left,
      M.apply_proj_of_subset Finset.subset_union_right,
      L.proj_apply_of_subset Finset.subset_union_left,
      M.proj_apply_of_subset Finset.subset_union_right]⟩

@[simp] theorem directSum_apply (L : RegLinear F S) (M : RegLinear F T) (x : ι → F) :
    L.directSum M x = L x + M x := rfl

end RegLinear

end MIPRE.CL

end

/- MIPRE.Foundations.CL.Basic -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/




section

/-!
# Conditionally linear functions

Blueprint `def:cl-function` (paper `linear.tex`, Definition `def:cl-func`; ledger node
`1.1.2`). The question distribution of every game in the pipeline is *conditionally linear*:
linear maps applied in stages to complementary register subspaces of `V = F^ι`, the register
subspace and the linear map of each stage being allowed to depend on the outputs of the
previous stages.

## Presentations and functions

The paper defines the *set* of `ℓ`-level CL functions on `V` inductively: the `0`-level one is
the zero function, and an `ℓ`-level one is any `L` of the form
`L(x) = L₁(x^{V₁}) + L_{>1, L₁(x^{V₁})}(x^{V_{>1}})` for complementary register subspaces
`V₁ ⊕ V_{>1} = V`, a linear map `L₁` on `V₁`, and `(ℓ-1)`-level CL functions `L_{>1,v}` on
`V_{>1}`, one for each value `v` of `L₁`. Everything downstream — the structure lemma
`lem:cl-kth`, the query interface of a sampler, the hiding tests of introspection — works with
the *decomposition data*, which the function does not determine. So the Lean object is the
data:

* `MIPRE.CL.CLFun F ι ℓ` is the type of `ℓ`-level **presentations** on the ambient space
  `ι → F`. A presentation of level `ℓ + 1` is `cons S L₁ next`: the coordinates `S : Finset ι`
  of the first register subspace `V₁ = V_S`, the first linear map `L₁ : RegLinear F S`, and the
  continuation `next : (ι → F) → CLFun F ι ℓ`, indexed by the value of `L₁`.
* `CLFun.eval` is the function presented:
  `eval (cons S L₁ next) x = L₁ x + eval (next (L₁ x)) (x^{V_{Sᶜ}})`.
* `CLFun.SupportedOn P T` says that `P` is a presentation *on `V_T`* in the paper's sense:
  `S ⊆ T`, and every continuation is on `V_{T \ S}`. The paper's `V_{>1}` is `V_{T \ S}`; it is
  not stored, because the level-`0` presentation `zero` is "the zero function on `V_{T'}`" for
  every `T'` (exactly as in the paper), and this keeps every construction free of
  dependent-type transport.
* `MIPRE.CL.IsCLFun ℓ T f` is the paper's notion itself: some `ℓ`-level presentation on `V_T`
  evaluates to `f`.

Two departures from the letter of the paper, both harmless: continuations are indexed by *all*
vectors rather than by the values of `L₁` (the others are never evaluated), and there is one
ambient space `F^ι` throughout, register subspaces of it playing the role of the paper's
`V_{>1}`, `U ⊕ V`, and so on.

## The structure lemma (`lem:cl-kth`)

`lem:cl-kth` attaches to an `ℓ`-level CL function its marginals `L_{≤k}`, factor spaces
`V_{k,u}` and stage maps `L_{k,u}`, `u` being the prefix `L_{<k}(x)`. Here:

* `CLFun.truncate k P` presents the `k`-th marginal (`P.truncate ℓ = P`, `truncate_self`),
  padded with trivial levels when `k` exceeds the level (`CLFun.lift`, the paper's
  `rk:higher-level`);
* `CLFun.factorAt P k x` and `CLFun.mapAt P k x` are the register subspace and the linear map
  applied at stage `k + 1` on the input `x`. They depend on `x` only through the prefix
  `L_{≤k}(x)`: `CLFun.factorOfPrefix` and `CLFun.mapOfPrefix` compute them from that prefix
  alone (`SupportedOn.factorOfPrefix_eval`, `SupportedOn.mapOfPrefix_eval`), which is what the
  `factor` and `linear` queries of a sampler answer;
* `SupportedOn.eval_truncate_eq_sum` is the decomposition `L_{≤k}(x) = ∑_{i ≤ k} x^{L_i}`, and
  `SupportedOn.disjoint_factorAt`, `SupportedOn.factorAt_subset` say that the factor spaces
  along a run are disjoint register subspaces of `V_T`. `CLFun.ExactlyOn P T` is the
  strengthening under which they partition `T` (`ExactlyOn.biUnion_factorAt`) — item (2) of
  `lem:cl-kth`, which samplers are required to satisfy.
-/

namespace MIPRE.CL

universe u v

/-- Presentations of `ℓ`-level conditionally linear functions on the ambient space `ι → F`
(blueprint `def:cl-function`). `cons S L₁ next` presents `x ↦ L₁ x + next (L₁ x) (x^{V_{Sᶜ}})`. -/
inductive CLFun (F : Type u) [Semiring F] (ι : Type v) [DecidableEq ι] : ℕ → Type (max u v)
  /-- The `0`-level presentation: the zero function. -/
  | zero : CLFun F ι 0
  /-- One more level in front: the register subspace `V_S`, a linear map `L₁` on it, and the
  continuation, chosen according to the value of `L₁`. -/
  | cons {ℓ : ℕ} (S : Finset ι) (L₁ : RegLinear F S) (next : (ι → F) → CLFun F ι ℓ) :
      CLFun F ι (ℓ + 1)

namespace CLFun

variable {F : Type u} [Semiring F] {ι : Type v} [DecidableEq ι] {ℓ : ℕ}

theorem eq_zero (P : CLFun F ι 0) : P = zero := by cases P; rfl

/-! ## Support -/
/-- `P.SupportedOn T`: `P` is a presentation on `V_T` — its first register subspace lies inside
`T`, and every continuation is a presentation on the complementary `V_{T \ S}`. -/
def SupportedOn : {ℓ : ℕ} → CLFun F ι ℓ → Finset ι → Prop
  | _, zero, _ => True
  | _, cons S _ next, T => S ⊆ T ∧ ∀ v, (next v).SupportedOn (T \ S)

@[simp] theorem supportedOn_zero (T : Finset ι) : (zero : CLFun F ι 0).SupportedOn T := trivial

@[simp] theorem supportedOn_cons {S : Finset ι} (L₁ : RegLinear F S)
    (next : (ι → F) → CLFun F ι ℓ) (T : Finset ι) :
    (cons S L₁ next).SupportedOn T ↔ S ⊆ T ∧ ∀ v, (next v).SupportedOn (T \ S) := Iff.rfl

theorem SupportedOn.mono {P : CLFun F ι ℓ} {T T' : Finset ι} (hP : P.SupportedOn T)
    (h : T ⊆ T') : P.SupportedOn T' := by
  induction P generalizing T T' with
  | zero => trivial
  | cons S L₁ next ih =>
    obtain ⟨hS, hnext⟩ := hP
    exact ⟨hS.trans h, fun v => ih v (hnext v) (Finset.sdiff_subset_sdiff h (Finset.Subset.refl S))⟩

/-! ## Levels: padding and marginals -/
/-- One more level at the bottom, acting on the register subspace `V_T` by the zero map: the
paper's `rk:higher-level`, every `ℓ`-level CL function being `(ℓ + 1)`-level. Padding with
`T = ∅` preserves every support; padding with the coordinates not yet used preserves exactness
(`ExactlyOn.lift`). -/
def lift (T : Finset ι) : {ℓ : ℕ} → CLFun F ι ℓ → CLFun F ι (ℓ + 1)
  | _, zero => cons T 0 fun _ => zero
  | _, cons S L₁ next => cons S L₁ fun v => (next v).lift (T \ S)

theorem SupportedOn.lift {P : CLFun F ι ℓ} {T T' : Finset ι} (hP : P.SupportedOn T)
    (h : T' ⊆ T) : (P.lift T').SupportedOn T := by
  induction P generalizing T T' with
  | zero => exact ⟨h, fun _ => trivial⟩
  | cons S L₁ next ih =>
    obtain ⟨hS, hnext⟩ := hP
    exact ⟨hS, fun v => ih v (hnext v) (Finset.sdiff_subset_sdiff h (Finset.Subset.refl S))⟩

/-- `n` trivial levels at the bottom. -/
def liftN (T : Finset ι) : (n : ℕ) → CLFun F ι ℓ → CLFun F ι (ℓ + n)
  | 0, P => P
  | n + 1, P => (P.liftN T n).lift T

/-- The first `k` levels of `P`: the `k`-th marginal `L_{≤k}` of `lem:cl-kth`. When `k` exceeds
the level of `P`, the missing levels are trivial. -/
def truncate : (k : ℕ) → {ℓ : ℕ} → CLFun F ι ℓ → CLFun F ι k
  | 0, _, _ => zero
  | k + 1, _, zero => (truncate k zero).lift ∅
  | k + 1, _, cons S L₁ next => cons S L₁ fun v => truncate k (next v)

@[simp] theorem truncate_zero (P : CLFun F ι ℓ) : P.truncate 0 = zero := by
  cases P <;> rfl

@[simp] theorem truncate_succ_cons {S : Finset ι} (L₁ : RegLinear F S)
    (next : (ι → F) → CLFun F ι ℓ) (k : ℕ) :
    (cons S L₁ next).truncate (k + 1) = cons S L₁ fun v => (next v).truncate k := rfl

theorem truncate_succ_zero (k : ℕ) :
    (zero : CLFun F ι 0).truncate (k + 1) = ((zero : CLFun F ι 0).truncate k).lift ∅ := rfl

/-- Item (4) of `lem:cl-kth`: `L = L_{≤ℓ}`. -/
@[simp] theorem truncate_self (P : CLFun F ι ℓ) : P.truncate ℓ = P := by
  induction P with
  | zero => rfl
  | cons S L₁ next ih =>
    rw [truncate_succ_cons]
    exact congrArg _ (funext ih)

/-- Item (1) of `lem:cl-kth`: the `k`-th marginal is a `k`-level CL function on the same space. -/
theorem SupportedOn.truncate {P : CLFun F ι ℓ} {T : Finset ι} (hP : P.SupportedOn T) (k : ℕ) :
    (P.truncate k).SupportedOn T := by
  induction k generalizing ℓ P T with
  | zero => trivial
  | succ k ih =>
    cases P with
    | zero => exact (ih (supportedOn_zero T)).lift (Finset.empty_subset T)
    | cons S L₁ next =>
      obtain ⟨hS, hnext⟩ := hP
      exact ⟨hS, fun v => ih (hnext v)⟩

/-! ## Exact support -/

/-- `P.ExactlyOn T`: `P` is a presentation on `V_T` whose last level leaves nothing over, so
that the factor spaces along every run partition `T` (`ExactlyOn.biUnion_factorAt`). This is
item (2) of `lem:cl-kth`, `V = ⊕ᵢ V_{i, L_{<i}(x)}`. -/
def ExactlyOn : {ℓ : ℕ} → CLFun F ι ℓ → Finset ι → Prop
  | _, zero, T => T = ∅
  | _, cons S _ next, T => S ⊆ T ∧ ∀ v, (next v).ExactlyOn (T \ S)

@[simp] theorem exactlyOn_zero (T : Finset ι) : (zero : CLFun F ι 0).ExactlyOn T ↔ T = ∅ :=
  Iff.rfl

@[simp] theorem exactlyOn_cons {S : Finset ι} (L₁ : RegLinear F S)
    (next : (ι → F) → CLFun F ι ℓ) (T : Finset ι) :
    (cons S L₁ next).ExactlyOn T ↔ S ⊆ T ∧ ∀ v, (next v).ExactlyOn (T \ S) := Iff.rfl

theorem ExactlyOn.supportedOn {P : CLFun F ι ℓ} {T : Finset ι} (hP : P.ExactlyOn T) :
    P.SupportedOn T := by
  induction P generalizing T with
  | zero => trivial
  | cons S L₁ next ih => exact ⟨hP.1, fun v => ih v (hP.2 v)⟩

theorem ExactlyOn.lift {P : CLFun F ι ℓ} {T : Finset ι} (hP : P.ExactlyOn T) :
    (P.lift T).ExactlyOn T := by
  induction P generalizing T with
  | zero => exact ⟨Finset.Subset.refl T, fun _ => Finset.sdiff_self T⟩
  | cons S L₁ next ih => exact ⟨hP.1, fun v => ih v (hP.2 v)⟩

theorem ExactlyOn.liftN {P : CLFun F ι ℓ} {T : Finset ι} (hP : P.ExactlyOn T) (n : ℕ) :
    (P.liftN T n).ExactlyOn T := by
  induction n with
  | zero => exact hP
  | succ n ih => exact ih.lift

/-! ## Evaluation -/

variable [Fintype ι]

/-- The function presented: `L(x) = x^{L₁} + L_{>1, x^{L₁}}(x^{V_{>1}})`. -/
def eval : {ℓ : ℕ} → CLFun F ι ℓ → (ι → F) → (ι → F)
  | _, zero, _ => 0
  | _, cons S L₁ next, x => L₁ x + (next (L₁ x)).eval (proj Sᶜ x)

@[simp] theorem eval_zero (x : ι → F) : (zero : CLFun F ι 0).eval x = 0 := rfl

@[simp] theorem eval_cons {S : Finset ι} (L₁ : RegLinear F S) (next : (ι → F) → CLFun F ι ℓ)
    (x : ι → F) : (cons S L₁ next).eval x = L₁ x + (next (L₁ x)).eval (proj Sᶜ x) := rfl

@[simp] theorem eval_zero_vec (P : CLFun F ι ℓ) : P.eval 0 = 0 := by
  induction P with
  | zero => rfl
  | cons S L₁ next ih => simp [ih]

/-- A presentation on `V_T` reads only the coordinates in `T`. -/
theorem SupportedOn.eval_proj_of_subset {P : CLFun F ι ℓ} {T U : Finset ι} (hP : P.SupportedOn T)
    (hTU : T ⊆ U) (x : ι → F) : P.eval (proj U x) = P.eval x := by
  induction P generalizing T U x with
  | zero => rfl
  | cons S L₁ next ih =>
    obtain ⟨hS, hnext⟩ := hP
    have hsub : T \ S ⊆ Sᶜ := fun i hi => by
      simp only [Finset.mem_sdiff] at hi
      simpa using hi.2
    simp only [eval_cons, L₁.apply_proj_of_subset (hS.trans hTU), proj_proj]
    rw [ih _ (hnext _) (Finset.subset_inter hsub (Finset.sdiff_subset.trans hTU)) x,
      ih _ (hnext _) hsub x]

/-- A presentation on `V_T` takes its values in `V_T`. -/
theorem SupportedOn.proj_eval {P : CLFun F ι ℓ} {T : Finset ι} (hP : P.SupportedOn T)
    (x : ι → F) : proj T (P.eval x) = P.eval x := by
  induction P generalizing T x with
  | zero => simp
  | cons S L₁ next ih =>
    obtain ⟨hS, hnext⟩ := hP
    simp only [eval_cons, map_add, L₁.proj_apply_of_subset hS]
    rw [← ih _ (hnext _) (proj Sᶜ x), proj_proj_of_subset' Finset.sdiff_subset]

theorem SupportedOn.proj_eval_of_subset {P : CLFun F ι ℓ} {T U : Finset ι} (hP : P.SupportedOn T)
    (h : T ⊆ U) (x : ι → F) : proj U (P.eval x) = P.eval x := by
  rw [← hP.proj_eval x, proj_proj_of_subset' h, hP.proj_eval]

theorem SupportedOn.proj_eval_of_disjoint {P : CLFun F ι ℓ} {T U : Finset ι}
    (hP : P.SupportedOn T) (h : Disjoint U T) (x : ι → F) : proj U (P.eval x) = 0 := by
  rw [← hP.proj_eval x, proj_proj_of_disjoint h]

/-! ## Evaluation of padded and truncated presentations -/

@[simp] theorem eval_lift (T : Finset ι) (P : CLFun F ι ℓ) (x : ι → F) :
    (P.lift T).eval x = P.eval x := by
  induction P generalizing T x with
  | zero => simp [lift]
  | cons S L₁ next ih => simp [lift, ih]

@[simp] theorem eval_liftN (T : Finset ι) (n : ℕ) (P : CLFun F ι ℓ) (x : ι → F) :
    (P.liftN T n).eval x = P.eval x := by
  induction n with
  | zero => rfl
  | succ n ih => simp [liftN, ih]

@[simp] theorem eval_truncate_zero (P : CLFun F ι 0) (k : ℕ) (x : ι → F) :
    (P.truncate k).eval x = 0 := by
  rw [P.eq_zero]
  induction k with
  | zero => rfl
  | succ k ih => rw [truncate_succ_zero, eval_lift, ih]

/-! ## The data of a stage -/

/-- The register subspace acted on at stage `k + 1` on the input `x`: the factor space
`V_{k+1,u}` of `lem:cl-kth`, `u = L_{≤k}(x)` the prefix. Beyond the level of `P` it is empty. -/
def factorAt : {ℓ : ℕ} → CLFun F ι ℓ → ℕ → (ι → F) → Finset ι
  | _, zero, _, _ => ∅
  | _, cons S _ _, 0, _ => S
  | _, cons S L₁ next, k + 1, x => (next (L₁ x)).factorAt k (proj Sᶜ x)

/-- The linear map applied at stage `k + 1` on the input `x`: the map `L_{k+1,u}` of
`lem:cl-kth`, `u = L_{≤k}(x)` the prefix, as an endomorphism of the ambient space. Beyond the
level of `P` it is zero. -/
def mapAt : {ℓ : ℕ} → CLFun F ι ℓ → ℕ → (ι → F) → ((ι → F) →ₗ[F] (ι → F))
  | _, zero, _, _ => 0
  | _, cons _ L₁ _, 0, _ => L₁.toLinearMap
  | _, cons S L₁ next, k + 1, x => (next (L₁ x)).mapAt k (proj Sᶜ x)

@[simp] theorem factorAt_zero (k : ℕ) (x : ι → F) : (zero : CLFun F ι 0).factorAt k x = ∅ := rfl

@[simp] theorem factorAt_cons_zero {S : Finset ι} (L₁ : RegLinear F S)
    (next : (ι → F) → CLFun F ι ℓ) (x : ι → F) : (cons S L₁ next).factorAt 0 x = S := rfl

@[simp] theorem factorAt_cons_succ {S : Finset ι} (L₁ : RegLinear F S)
    (next : (ι → F) → CLFun F ι ℓ) (k : ℕ) (x : ι → F) :
    (cons S L₁ next).factorAt (k + 1) x = (next (L₁ x)).factorAt k (proj Sᶜ x) := rfl

@[simp] theorem mapAt_zero (k : ℕ) (x : ι → F) : (zero : CLFun F ι 0).mapAt k x = 0 := rfl

@[simp] theorem mapAt_cons_zero {S : Finset ι} (L₁ : RegLinear F S)
    (next : (ι → F) → CLFun F ι ℓ) (x : ι → F) :
    (cons S L₁ next).mapAt 0 x = L₁.toLinearMap := rfl

@[simp] theorem mapAt_cons_succ {S : Finset ι} (L₁ : RegLinear F S)
    (next : (ι → F) → CLFun F ι ℓ) (k : ℕ) (x : ι → F) :
    (cons S L₁ next).mapAt (k + 1) x = (next (L₁ x)).mapAt k (proj Sᶜ x) := rfl

/-- The factor spaces along a run lie in `T`. -/
theorem SupportedOn.factorAt_subset {P : CLFun F ι ℓ} {T : Finset ι} (hP : P.SupportedOn T)
    (k : ℕ) (x : ι → F) : P.factorAt k x ⊆ T := by
  induction P generalizing T k x with
  | zero => simp
  | cons S L₁ next ih =>
    obtain ⟨hS, hnext⟩ := hP
    cases k with
    | zero => exact hS
    | succ k => exact (ih _ (hnext _) k _).trans Finset.sdiff_subset

/-- The factor spaces along a run are pairwise disjoint. -/
theorem SupportedOn.disjoint_factorAt {P : CLFun F ι ℓ} {T : Finset ι} (hP : P.SupportedOn T)
    {i j : ℕ} (hij : i < j) (x : ι → F) : Disjoint (P.factorAt i x) (P.factorAt j x) := by
  induction P generalizing T i j x with
  | zero => simp
  | cons S L₁ next ih =>
    obtain ⟨hS, hnext⟩ := hP
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
    cases i with
    | zero =>
      rw [factorAt_cons_zero, factorAt_cons_succ]
      exact Finset.disjoint_of_subset_right ((hnext _).factorAt_subset j _) Finset.disjoint_sdiff
    | succ i =>
      rw [factorAt_cons_succ, factorAt_cons_succ]
      exact ih _ (hnext _) (by omega) _

/-- The stage maps of a presentation on `V_T` read only the coordinates in `T`. -/
theorem SupportedOn.mapAt_apply_proj {P : CLFun F ι ℓ} {T U : Finset ι} (hP : P.SupportedOn T)
    (hTU : T ⊆ U) (k : ℕ) (x y : ι → F) : P.mapAt k x (proj U y) = P.mapAt k x y := by
  induction P generalizing T U k x y with
  | zero => simp
  | cons S L₁ next ih =>
    obtain ⟨hS, hnext⟩ := hP
    cases k with
    | zero =>
      rw [mapAt_cons_zero, RegLinear.toLinearMap_apply, RegLinear.toLinearMap_apply]
      exact L₁.apply_proj_of_subset (hS.trans hTU) y
    | succ k =>
      rw [mapAt_cons_succ]
      exact ih _ (hnext _) (Finset.sdiff_subset.trans hTU) k _ y

/-- Item (3) of `lem:cl-kth`: `L_{≤k}(x) = ∑_{i ≤ k} x^{L_i}`, the marginal is the sum of the
stage maps applied to the input. -/
theorem SupportedOn.eval_truncate_eq_sum {P : CLFun F ι ℓ} {T : Finset ι} (hP : P.SupportedOn T)
    (k : ℕ) (x : ι → F) : (P.truncate k).eval x = ∑ i ∈ Finset.range k, P.mapAt i x x := by
  induction k generalizing ℓ P T x with
  | zero => simp
  | succ k ih =>
    cases P with
    | zero => simp
    | cons S L₁ next =>
      obtain ⟨hS, hnext⟩ := hP
      have hsub : T \ S ⊆ Sᶜ := fun i hi => by
        simp only [Finset.mem_sdiff] at hi
        simpa using hi.2
      rw [truncate_succ_cons, eval_cons, ih (hnext (L₁ x)) (proj Sᶜ x), Finset.sum_range_succ',
        mapAt_cons_zero, RegLinear.toLinearMap_apply, add_comm]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mapAt_cons_succ, (hnext (L₁ x)).mapAt_apply_proj hsub i (proj Sᶜ x) x]

/-! ## Stage data from the prefix -/

/-- The factor space at stage `k + 1`, read off the prefix `u = L_{≤k}(x)` rather than the
input `x`: the paper's `V_{k+1,u}`. The prefix determines the branch taken at each earlier
stage — its `V_S`-component is the value of that stage's map — and this is how a sampler's
`factor` query is answered. -/
def factorOfPrefix : {ℓ : ℕ} → CLFun F ι ℓ → ℕ → (ι → F) → Finset ι
  | _, zero, _, _ => ∅
  | _, cons S _ _, 0, _ => S
  | _, cons S _ next, k + 1, u => (next (proj S u)).factorOfPrefix k (proj Sᶜ u)

/-- The linear map at stage `k + 1`, read off the prefix `u = L_{≤k}(x)`: the paper's
`L_{k+1,u}`; how a sampler's `linear` query is answered. -/
def mapOfPrefix : {ℓ : ℕ} → CLFun F ι ℓ → ℕ → (ι → F) → ((ι → F) →ₗ[F] (ι → F))
  | _, zero, _, _ => 0
  | _, cons _ L₁ _, 0, _ => L₁.toLinearMap
  | _, cons S _ next, k + 1, u => (next (proj S u)).mapOfPrefix k (proj Sᶜ u)

@[simp] theorem factorOfPrefix_zero (k : ℕ) (u : ι → F) :
    (zero : CLFun F ι 0).factorOfPrefix k u = ∅ := rfl

@[simp] theorem factorOfPrefix_cons_zero {S : Finset ι} (L₁ : RegLinear F S)
    (next : (ι → F) → CLFun F ι ℓ) (u : ι → F) : (cons S L₁ next).factorOfPrefix 0 u = S := rfl

@[simp] theorem factorOfPrefix_cons_succ {S : Finset ι} (L₁ : RegLinear F S)
    (next : (ι → F) → CLFun F ι ℓ) (k : ℕ) (u : ι → F) :
    (cons S L₁ next).factorOfPrefix (k + 1) u =
      (next (proj S u)).factorOfPrefix k (proj Sᶜ u) := rfl

@[simp] theorem mapOfPrefix_zero (k : ℕ) (u : ι → F) :
    (zero : CLFun F ι 0).mapOfPrefix k u = 0 := rfl

@[simp] theorem mapOfPrefix_cons_zero {S : Finset ι} (L₁ : RegLinear F S)
    (next : (ι → F) → CLFun F ι ℓ) (u : ι → F) :
    (cons S L₁ next).mapOfPrefix 0 u = L₁.toLinearMap := rfl

@[simp] theorem mapOfPrefix_cons_succ {S : Finset ι} (L₁ : RegLinear F S)
    (next : (ι → F) → CLFun F ι ℓ) (k : ℕ) (u : ι → F) :
    (cons S L₁ next).mapOfPrefix (k + 1) u =
      (next (proj S u)).mapOfPrefix k (proj Sᶜ u) := rfl

/-- The two components of the prefix `L_{≤(k+1)}(x) = L₁ x + r` of a presentation
`cons S L₁ next` on `V_T`: `L₁ x` on `V_S`, and `r`, the prefix of the continuation, on
`V_{T \ S}`. -/
theorem SupportedOn.proj_eval_truncate_succ {S : Finset ι} {L₁ : RegLinear F S}
    {next : (ι → F) → CLFun F ι ℓ} {T : Finset ι} (hP : (cons S L₁ next).SupportedOn T)
    (k : ℕ) (x : ι → F) :
    proj S (((cons S L₁ next).truncate (k + 1)).eval x) = L₁ x ∧
      proj Sᶜ (((cons S L₁ next).truncate (k + 1)).eval x) =
        ((next (L₁ x)).truncate k).eval (proj Sᶜ x) := by
  obtain ⟨hS, hnext⟩ := hP
  have hr := (hnext (L₁ x)).truncate k
  have hsub : T \ S ⊆ Sᶜ := fun i hi => by
    simp only [Finset.mem_sdiff] at hi
    simpa using hi.2
  rw [truncate_succ_cons, eval_cons]
  constructor
  · rw [map_add, L₁.proj_apply, hr.proj_eval_of_disjoint Finset.disjoint_sdiff, add_zero]
  · rw [map_add, L₁.proj_compl_apply, zero_add, hr.proj_eval_of_subset hsub]

/-- The factor space at a stage is determined by the prefix: `factorOfPrefix` computes
`factorAt`. This is what makes the paper's indexing `V_{k,u}` by `u ∈ L_{<k}(V)` well defined. -/
theorem SupportedOn.factorOfPrefix_eval {P : CLFun F ι ℓ} {T : Finset ι} (hP : P.SupportedOn T)
    (k : ℕ) (x : ι → F) : P.factorOfPrefix k ((P.truncate k).eval x) = P.factorAt k x := by
  induction P generalizing T k x with
  | zero => rfl
  | cons S L₁ next ih =>
    cases k with
    | zero => rfl
    | succ k =>
      obtain ⟨h₁, h₂⟩ := hP.proj_eval_truncate_succ k x
      rw [factorOfPrefix_cons_succ, h₁, h₂, factorAt_cons_succ]
      exact ih _ (hP.2 _) k _

/-- The linear map at a stage is determined by the prefix: `mapOfPrefix` computes `mapAt`. -/
theorem SupportedOn.mapOfPrefix_eval {P : CLFun F ι ℓ} {T : Finset ι} (hP : P.SupportedOn T)
    (k : ℕ) (x : ι → F) : P.mapOfPrefix k ((P.truncate k).eval x) = P.mapAt k x := by
  induction P generalizing T k x with
  | zero => rfl
  | cons S L₁ next ih =>
    cases k with
    | zero => rfl
    | succ k =>
      obtain ⟨h₁, h₂⟩ := hP.proj_eval_truncate_succ k x
      rw [mapOfPrefix_cons_succ, h₁, h₂, mapAt_cons_succ]
      exact ih _ (hP.2 _) k _

/-- Item (2) of `lem:cl-kth`: along every run, the factor spaces partition the coordinates. -/
theorem ExactlyOn.biUnion_factorAt {P : CLFun F ι ℓ} {T : Finset ι} (hP : P.ExactlyOn T)
    (x : ι → F) : (Finset.range ℓ).biUnion (fun i => P.factorAt i x) = T := by
  induction P generalizing T x with
  | zero => simpa using hP.symm
  | cons S L₁ next ih =>
    obtain ⟨hS, hnext⟩ := hP
    have h := ih (L₁ x) (hnext (L₁ x)) (proj Sᶜ x)
    ext i
    simp only [Finset.mem_biUnion, Finset.mem_range]
    constructor
    · rintro ⟨k, hk, hi⟩
      cases k with
      | zero => exact hS hi
      | succ k =>
        have : i ∈ T \ S := h ▸ Finset.mem_biUnion.mpr ⟨k, Finset.mem_range.mpr (by omega), hi⟩
        exact (Finset.mem_sdiff.mp this).1
    · intro hi
      by_cases hiS : i ∈ S
      · exact ⟨0, by omega, hiS⟩
      · obtain ⟨k, hk, hik⟩ := Finset.mem_biUnion.mp (h ▸ Finset.mem_sdiff.mpr ⟨hi, hiS⟩)
        exact ⟨k + 1, by simpa using Finset.mem_range.mp hk, hik⟩

end CLFun

/-! ## The paper's notion -/

variable {F : Type u} [Semiring F] {ι : Type v} [DecidableEq ι] [Fintype ι] {ℓ : ℕ}

/-- Blueprint `def:cl-function`: `f` is an `ℓ`-level conditionally linear function on `V_T` if
some `ℓ`-level presentation on `V_T` evaluates to it. -/
def IsCLFun (ℓ : ℕ) (T : Finset ι) (f : (ι → F) → (ι → F)) : Prop :=
  ∃ P : CLFun F ι ℓ, P.SupportedOn T ∧ P.eval = f

/-- The paper's `rk:higher-level`: an `ℓ`-level CL function is `(ℓ + 1)`-level. -/
theorem IsCLFun.succ {T : Finset ι} {f : (ι → F) → (ι → F)} (h : IsCLFun ℓ T f) :
    IsCLFun (ℓ + 1) T f := by
  obtain ⟨P, hP, rfl⟩ := h
  exact ⟨P.lift ∅, hP.lift (Finset.empty_subset T), funext fun x => P.eval_lift ∅ x⟩

theorem IsCLFun.of_le {ℓ' : ℕ} {T : Finset ι} {f : (ι → F) → (ι → F)} (h : IsCLFun ℓ T f)
    (hℓ : ℓ ≤ ℓ') : IsCLFun ℓ' T f := by
  induction hℓ with
  | refl => exact h
  | step _ ih => exact ih.succ

end MIPRE.CL

end

/- MIPRE.Foundations.CL.Closure -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/







section

/-!
# Closure properties of conditionally linear functions, and CL distributions

Paper `linear.tex`: concatenation (`lem:cl-concat`) and direct sums (`lem:cl-func-prod`) of
conditionally linear functions, and the conditionally linear distribution of a pair of CL
functions (`def:cl-dist`); blueprint `def:cl-function` and `lem:cl-closure`, ledger node
`1.1.2`.

Both constructions are on presentations (`MIPRE.CL.CLFun`) and are hypothesis-free; the
hypotheses of the paper's lemmas — the pieces live on disjoint register subspaces — enter only
in the evaluation lemmas (`SupportedOn.eval_concat`, `SupportedOn.eval_directSum`), which say
that the constructions present the functions the paper writes down, and in the support
lemmas. The paper's statements about *functions* follow as `IsCLFun.concat` and
`IsCLFun.directSum`.

* `CLFun.concat L R`: run `L` (level `k`), then the `R_u` (level `ℓ`) selected by its output;
  level `ℓ + k` — the paper's `T(x) = L(x^U) + R_{L(x^U)}(x^V)` on `U ⊕ V`, here for `L` on
  `V_U`, the `R_u` on `V_W`, `U` and `W` disjoint.
* `CLFun.directSum P Q`: stage by stage, the register subspaces are joined and the two
  continuations run side by side, each selected by its own component of the joint output;
  the paper's `⊕ⱼ L⁽ʲ⁾`, two summands at a time (`liftN` pads to a common level, the paper's
  `ℓ = maxⱼ ℓⱼ`).
* `MIPRE.CL.clDist L R`: the law of `(L x, R x)` for `x` uniform, as a real-valued probability
  mass function on pairs, the format of `MIPRE.Game`.

The paper's third closure property, downsizing to `𝔽₂` (`lem:cl-downsize`), needs the self-dual
bases of blueprint `lem:self-dual-basis` and is not here.
-/

namespace MIPRE.CL

universe u v

namespace CLFun

variable {F : Type u} [Semiring F] {ι : Type v} [DecidableEq ι] {k ℓ : ℕ}

/-! ## Concatenation (`lem:cl-concat`) -/

/-- The concatenation of `L` (level `k`) with the family `R` (level `ℓ`): run `L`, then the
`R_u` selected by its output `u`. The paper's `T(x) = L(x^U) + R_{L(x^U)}(x^V)`; here `U` and
`V` are the supports of the two sides (`SupportedOn.eval_concat`). -/
def concat : {k : ℕ} → CLFun F ι k → ((ι → F) → CLFun F ι ℓ) → CLFun F ι (ℓ + k)
  | _, zero, R => R 0
  | _, cons S L₁ next, R => cons S L₁ fun v => (next v).concat fun w => R (v + w)

@[simp] theorem concat_zero (R : (ι → F) → CLFun F ι ℓ) :
    (zero : CLFun F ι 0).concat R = R 0 := rfl

@[simp] theorem concat_cons {S : Finset ι} (L₁ : RegLinear F S) (next : (ι → F) → CLFun F ι k)
    (R : (ι → F) → CLFun F ι ℓ) :
    (cons S L₁ next).concat R = cons S L₁ fun v => (next v).concat fun w => R (v + w) := rfl

theorem SupportedOn.concat {L : CLFun F ι k} {R : (ι → F) → CLFun F ι ℓ} {U W : Finset ι}
    (hL : L.SupportedOn U) (hR : ∀ u, (R u).SupportedOn W) (hUW : Disjoint U W) :
    (L.concat R).SupportedOn (U ∪ W) := by
  induction L generalizing R U with
  | zero => exact (hR 0).mono Finset.subset_union_right
  | cons S L₁ next ih =>
    obtain ⟨hS, hnext⟩ := hL
    refine ⟨hS.trans Finset.subset_union_left, fun v => ?_⟩
    rw [Finset.union_sdiff_distrib,
      Finset.sdiff_eq_self_of_disjoint (Finset.disjoint_of_subset_left hS hUW).symm]
    exact ih v (hnext v) (fun w => hR _) (Finset.disjoint_of_subset_left Finset.sdiff_subset hUW)

theorem ExactlyOn.concat {L : CLFun F ι k} {R : (ι → F) → CLFun F ι ℓ} {U W : Finset ι}
    (hL : L.ExactlyOn U) (hR : ∀ u, (R u).ExactlyOn W) (hUW : Disjoint U W) :
    (L.concat R).ExactlyOn (U ∪ W) := by
  induction L generalizing R U with
  | zero =>
    have hU : U = ∅ := hL
    rw [concat_zero, hU, Finset.empty_union]
    exact hR 0
  | cons S L₁ next ih =>
    obtain ⟨hS, hnext⟩ := hL
    refine ⟨hS.trans Finset.subset_union_left, fun v => ?_⟩
    rw [Finset.union_sdiff_distrib,
      Finset.sdiff_eq_self_of_disjoint (Finset.disjoint_of_subset_left hS hUW).symm]
    exact ih v (hnext v) (fun w => hR _) (Finset.disjoint_of_subset_left Finset.sdiff_subset hUW)

/-! ## Direct sums (`lem:cl-func-prod`) -/

/-- The direct sum of two presentations of the same level (`lem:cl-func-prod`, two summands;
`liftN` pads to a common level): stage by stage, the register subspaces are joined and the
continuations run side by side, each selected by its own component of the joint output. -/
def directSum : {ℓ : ℕ} → CLFun F ι ℓ → CLFun F ι ℓ → CLFun F ι ℓ
  | _, zero, zero => zero
  | _, cons S L₁ next, cons S' L₁' next' =>
    cons (S ∪ S') (L₁.directSum L₁') fun v => (next (proj S v)).directSum (next' (proj S' v))

@[simp] theorem directSum_zero : (zero : CLFun F ι 0).directSum zero = zero := rfl

@[simp] theorem directSum_cons {S S' : Finset ι} (L₁ : RegLinear F S) (L₁' : RegLinear F S')
    (next next' : (ι → F) → CLFun F ι ℓ) :
    (cons S L₁ next).directSum (cons S' L₁' next') =
      cons (S ∪ S') (L₁.directSum L₁') fun v =>
        (next (proj S v)).directSum (next' (proj S' v)) := rfl

/-- The remainders of a direct sum of presentations on disjoint `V_T`, `V_{T'}`. -/
theorem union_sdiff_union {S S' T T' : Finset ι} (hS : S ⊆ T) (hS' : S' ⊆ T')
    (hTT' : Disjoint T T') : (T ∪ T') \ (S ∪ S') = (T \ S) ∪ (T' \ S') := by
  ext i
  have hTS' : i ∈ T → i ∉ S' := fun hi hi' => Finset.disjoint_left.mp hTT' hi (hS' hi')
  have hT'S : i ∈ T' → i ∉ S := fun hi hi' => Finset.disjoint_left.mp hTT' (hS hi') hi
  simp only [Finset.mem_sdiff, Finset.mem_union, not_or]
  tauto

theorem SupportedOn.directSum {P Q : CLFun F ι ℓ} {T T' : Finset ι} (hP : P.SupportedOn T)
    (hQ : Q.SupportedOn T') (hTT' : Disjoint T T') : (P.directSum Q).SupportedOn (T ∪ T') := by
  induction P generalizing T T' with
  | zero =>
    rw [Q.eq_zero]
    trivial
  | cons S L₁ next ih =>
    cases Q with
    | cons S' L₁' next' =>
      obtain ⟨hS, hnext⟩ := hP
      obtain ⟨hS', hnext'⟩ := hQ
      refine ⟨Finset.union_subset_union hS hS', fun v => ?_⟩
      show ((next (proj S v)).directSum (next' (proj S' v))).SupportedOn ((T ∪ T') \ (S ∪ S'))
      rw [union_sdiff_union hS hS' hTT']
      exact ih _ (hnext _) (hnext' _) (Finset.disjoint_of_subset_left Finset.sdiff_subset
        (Finset.disjoint_of_subset_right Finset.sdiff_subset hTT'))

theorem ExactlyOn.directSum {P Q : CLFun F ι ℓ} {T T' : Finset ι} (hP : P.ExactlyOn T)
    (hQ : Q.ExactlyOn T') (hTT' : Disjoint T T') : (P.directSum Q).ExactlyOn (T ∪ T') := by
  induction P generalizing T T' with
  | zero =>
    rw [Q.eq_zero] at hQ ⊢
    have hT : T = ∅ := hP
    have hT' : T' = ∅ := hQ
    show T ∪ T' = ∅
    rw [hT, hT', Finset.empty_union]
  | cons S L₁ next ih =>
    cases Q with
    | cons S' L₁' next' =>
      obtain ⟨hS, hnext⟩ := hP
      obtain ⟨hS', hnext'⟩ := hQ
      refine ⟨Finset.union_subset_union hS hS', fun v => ?_⟩
      show ((next (proj S v)).directSum (next' (proj S' v))).ExactlyOn ((T ∪ T') \ (S ∪ S'))
      rw [union_sdiff_union hS hS' hTT']
      exact ih _ (hnext _) (hnext' _) (Finset.disjoint_of_subset_left Finset.sdiff_subset
        (Finset.disjoint_of_subset_right Finset.sdiff_subset hTT'))

/-! ## Evaluation -/

variable [Fintype ι]

/-- The concatenation presents `x ↦ L(x) + R_{L(x)}(x)`, when `L` is on `V_U`, the `R_u` on
`V_W`, and `U`, `W` are disjoint. -/
theorem SupportedOn.eval_concat {L : CLFun F ι k} {R : (ι → F) → CLFun F ι ℓ} {U W : Finset ι}
    (hL : L.SupportedOn U) (hR : ∀ u, (R u).SupportedOn W) (hUW : Disjoint U W) (x : ι → F) :
    (L.concat R).eval x = L.eval x + (R (L.eval x)).eval x := by
  induction L generalizing R U x with
  | zero => simp
  | cons S L₁ next ih =>
    obtain ⟨hS, hnext⟩ := hL
    have hWS : W ⊆ Sᶜ := fun i hi =>
      Finset.mem_compl.mpr fun hiS => Finset.disjoint_left.mp hUW (hS hiS) hi
    rw [concat_cons, eval_cons, eval_cons,
      ih _ (hnext _) (fun w => hR _) (Finset.disjoint_of_subset_left Finset.sdiff_subset hUW)
        (proj Sᶜ x),
      (hR _).eval_proj_of_subset hWS, add_assoc]

/-- The direct sum presents the sum of the two functions, when they are on disjoint register
subspaces. -/
theorem SupportedOn.eval_directSum {P Q : CLFun F ι ℓ} {T T' : Finset ι} (hP : P.SupportedOn T)
    (hQ : Q.SupportedOn T') (hTT' : Disjoint T T') (x : ι → F) :
    (P.directSum Q).eval x = P.eval x + Q.eval x := by
  induction P generalizing T T' x with
  | zero =>
    rw [Q.eq_zero]
    simp
  | cons S L₁ next ih =>
    cases Q with
    | cons S' L₁' next' =>
      obtain ⟨hS, hnext⟩ := hP
      obtain ⟨hS', hnext'⟩ := hQ
      have hSS' : Disjoint S S' :=
        Finset.disjoint_of_subset_left hS (Finset.disjoint_of_subset_right hS' hTT')
      have h₁ : proj S (L₁.directSum L₁' x) = L₁ x := by
        rw [RegLinear.directSum_apply, map_add, L₁.proj_apply, L₁'.proj_apply_of_disjoint hSS',
          add_zero]
      have h₂ : proj S' (L₁.directSum L₁' x) = L₁' x := by
        rw [RegLinear.directSum_apply, map_add, L₁.proj_apply_of_disjoint hSS'.symm,
          L₁'.proj_apply, zero_add]
      have hsub : T \ S ⊆ (S ∪ S')ᶜ := fun i hi => by
        rw [Finset.mem_sdiff] at hi
        rw [Finset.mem_compl, Finset.mem_union]
        exact fun h => h.elim hi.2 fun h' => Finset.disjoint_left.mp hTT' hi.1 (hS' h')
      have hsub' : T' \ S' ⊆ (S ∪ S')ᶜ := fun i hi => by
        rw [Finset.mem_sdiff] at hi
        rw [Finset.mem_compl, Finset.mem_union]
        exact fun h => h.elim (fun h' => Finset.disjoint_left.mp hTT' (hS h') hi.1) hi.2
      have hS₁ : T \ S ⊆ Sᶜ := fun i hi => by
        rw [Finset.mem_sdiff] at hi
        exact Finset.mem_compl.mpr hi.2
      have hS₂ : T' \ S' ⊆ S'ᶜ := fun i hi => by
        rw [Finset.mem_sdiff] at hi
        exact Finset.mem_compl.mpr hi.2
      rw [directSum_cons, eval_cons, h₁, h₂,
        ih _ (hnext _) (hnext' _) (Finset.disjoint_of_subset_left Finset.sdiff_subset
          (Finset.disjoint_of_subset_right Finset.sdiff_subset hTT')) (proj (S ∪ S')ᶜ x),
        eval_cons, eval_cons, RegLinear.directSum_apply,
        (hnext _).eval_proj_of_subset hsub, (hnext' _).eval_proj_of_subset hsub',
        (hnext _).eval_proj_of_subset hS₁, (hnext' _).eval_proj_of_subset hS₂,
        add_add_add_comm]

end CLFun

/-! ## The paper's statements -/

section Statements

variable {F : Type u} [Semiring F] {ι : Type v} [DecidableEq ι] [Fintype ι] {k ℓ : ℕ}

/-- `lem:cl-concat`: if `f` is a `k`-level CL function on `V_U` and each `g u` an `ℓ`-level
one on `V_W`, `U` and `W` disjoint, then `x ↦ f x + g (f x) x` is a `(k + ℓ)`-level CL
function on `V_{U ∪ W}`. -/
theorem IsCLFun.concat {U W : Finset ι} {f : (ι → F) → (ι → F)} {g : (ι → F) → (ι → F) → (ι → F)}
    (hf : IsCLFun k U f) (hg : ∀ u, IsCLFun ℓ W (g u)) (hUW : Disjoint U W) :
    IsCLFun (ℓ + k) (U ∪ W) fun x => f x + g (f x) x := by
  obtain ⟨L, hL, rfl⟩ := hf
  choose R hR hRg using hg
  refine ⟨L.concat R, hL.concat hR hUW, funext fun x => ?_⟩
  rw [hL.eval_concat hR hUW, hRg]

/-- `lem:cl-func-prod`, two summands of the same level: the sum of an `ℓ`-level CL function on
`V_T` and one on `V_{T'}`, `T` and `T'` disjoint, is an `ℓ`-level CL function on `V_{T ∪ T'}`. -/
theorem IsCLFun.directSum {T T' : Finset ι} {f g : (ι → F) → (ι → F)} (hf : IsCLFun ℓ T f)
    (hg : IsCLFun ℓ T' g) (hTT' : Disjoint T T') : IsCLFun ℓ (T ∪ T') (f + g) := by
  obtain ⟨P, hP, rfl⟩ := hf
  obtain ⟨Q, hQ, rfl⟩ := hg
  exact ⟨P.directSum Q, hP.directSum hQ hTT', funext fun x => hP.eval_directSum hQ hTT' x⟩

/-- `lem:cl-func-prod` with summands of different levels: the sum is CL of level the maximum. -/
theorem IsCLFun.directSum' {T T' : Finset ι} {f g : (ι → F) → (ι → F)} (hf : IsCLFun k T f)
    (hg : IsCLFun ℓ T' g) (hTT' : Disjoint T T') : IsCLFun (max k ℓ) (T ∪ T') (f + g) :=
  (hf.of_le (le_max_left k ℓ)).directSum (hg.of_le (le_max_right k ℓ)) hTT'

end Statements

/-! ## Conditionally linear distributions (`def:cl-dist`) -/

section Distribution

variable {F : Type u} [Fintype F] [DecidableEq F] {ι : Type v} [DecidableEq ι] [Fintype ι]

/-- The conditionally linear distribution of a pair of functions (`def:cl-dist`): the law of
`(L x, R x)` for `x` uniform in `F^ι`, as a real-valued probability mass function on pairs, the
format of the question distribution of a `MIPRE.Game`. -/
noncomputable def clDist (L R : (ι → F) → (ι → F)) (a b : ι → F) : ℝ :=
  ((Finset.univ.filter fun x => L x = a ∧ R x = b).card : ℝ) / Fintype.card (ι → F)

theorem clDist_nonneg (L R : (ι → F) → (ι → F)) (a b : ι → F) : 0 ≤ clDist L R a b :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

theorem sum_clDist [Nonempty F] (L R : (ι → F) → (ι → F)) :
    ∑ a, ∑ b, clDist L R a b = 1 := by
  have hcard : (0 : ℝ) < Fintype.card (ι → F) := by exact_mod_cast Fintype.card_pos
  have key : ∑ p : (ι → F) × (ι → F),
      ((Finset.univ.filter fun x => L x = p.1 ∧ R x = p.2).card : ℝ) =
        Fintype.card (ι → F) := by
    rw [← Nat.cast_sum, ← Finset.card_univ, Finset.card_eq_sum_card_fiberwise
      (f := fun x => (L x, R x)) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
    congr 1
    refine Finset.sum_congr rfl ?_
    rintro ⟨a, b⟩ _
    exact congrArg Finset.card (Finset.filter_congr fun x _ => by simp)
  rw [← Fintype.sum_prod_type' fun a b => clDist L R a b]
  simp only [clDist, div_eq_mul_inv, ← Finset.sum_mul, key, mul_inv_cancel₀ hcard.ne']

end Distribution

end MIPRE.CL

end


