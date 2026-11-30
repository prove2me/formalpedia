-- Prove2me | Definitions.hex_49.hex_e4.Def_Scott1980_Neighborhood_Definition71
-- name    : Scott1980_Neighborhood_Definition71
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-29T18:56:24.49528+00:00
-- url     : https://prove2.me/theorems/49e40bbb-f04c-4fb6-bffc-5666d1c813f9
-- title:
--   Definition71
-- statement:
--   Definitions and structural lemmas for Definition71, from Lars Warren Ericson (catskillsresearch/scott1980; see pinned Apache-2.0 LICENSE, NOTICE, and formalization.yaml)'s pinned Scott 1981: Universality of the neighborhood system U (Theorem 8.8) development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Definition71.lean

import Definitions.hex_55.hex_74.Def_Scott1980_Neighborhood_Basic
import Definitions.hex_30.hex_44.Def_Scott1980_Neighborhood_Exercise315
import Definitions.hex_0f.hex_08.Def_Scott1980_Neighborhood_Recursive
import Theorems.hex_18.hex_f1.Thm_Domain_Recursive_REPred_comp
import Theorems.hex_de.hex_eb.Thm_Domain_Recursive_REPred_of_iff
import Theorems.hex_32.hex_59.Thm_Domain_Recursive_RecDecidable_comp
import Theorems.hex_c2.hex_b0.Thm_Domain_Recursive_RecDecidable_of_iff
import Theorems.hex_17.hex_85.Thm_Domain_Recursive_isOne_one
import Theorems.hex_8d.hex_3d.Thm_Domain_Recursive_isOne_zero
import Theorems.hex_94.hex_b1.Thm_Domain_Recursive_natEqChar_eq_one_iff
import Theorems.hex_89.hex_81.Thm_Domain_Recursive_recDecidable_of_forall
import Theorems.hex_89.hex_50.Thm_P2M_Scott1980_Neighborhood_ApproximableMap__mem_toElementMap__b047a4182865
import Theorems.hex_19.hex_76.Thm_Scott1980_Neighborhood_ApproximableMap_comp_rel
import Theorems.hex_74.hex_10.Thm_Scott1980_Neighborhood_ApproximableMap_idMap_rel
import Theorems.hex_3a.hex_38.Thm_Scott1980_Neighborhood_ApproximableMap_iterMap_succ
import Theorems.hex_5f.hex_44.Thm_Scott1980_Neighborhood_ApproximableMap_iterMap_zero
import Theorems.hex_fe.hex_9c.Thm_Scott1980_Neighborhood_ApproximableMap_mem_fixElement
import Theorems.hex_b2.hex_d7.Thm_Scott1980_Neighborhood_ApproximableMap_mem_toElementMap
import Theorems.hex_bf.hex_32.Thm_Scott1980_Neighborhood_ApproximableMap_toElementMap_idMap
import Theorems.hex_f6.hex_08.Thm_Scott1980_Neighborhood_Exercise722_capNonempty_iff_consistent
import Theorems.hex_f6.hex_35.Thm_Scott1980_Neighborhood_Exercise722_catEps_accept
import Theorems.hex_14.hex_50.Thm_Scott1980_Neighborhood_Exercise722_catEps_start
import Theorems.hex_6f.hex_ef.Thm_Scott1980_Neighborhood_Exercise722_catEps_step_inl_none
import Theorems.hex_f4.hex_6d.Thm_Scott1980_Neighborhood_Exercise722_catEps_step_inl_some
import Theorems.hex_57.hex_b3.Thm_Scott1980_Neighborhood_Exercise722_catEps_step_inr_none
import Theorems.hex_81.hex_62.Thm_Scott1980_Neighborhood_Exercise722_catEps_step_inr_some
import Theorems.hex_2b.hex_c6.Thm_Scott1980_Neighborhood_Exercise722_consistentB_iff
import Theorems.hex_47.hex_92.Thm_Scott1980_Neighborhood_Exercise722_denote_emptyExpr
import Theorems.hex_06.hex_0a.Thm_Scott1980_Neighborhood_Exercise722_sigmaDFA_accepts
import Theorems.hex_27.hex_38.Thm_Scott1980_Neighborhood_NeighborhoodSystem_mem_principal
attribute [local simp] Domain.Recursive.isOne_one
attribute [local simp] Domain.Recursive.isOne_zero
attribute [local simp] Domain.Recursive.natEqChar_eq_one_iff
attribute [local simp] P2M_Scott1980_Neighborhood_ApproximableMap__mem_toElementMap__b047a4182865
attribute [local simp] Scott1980.Neighborhood.ApproximableMap.comp_rel
attribute [local simp] Scott1980.Neighborhood.ApproximableMap.idMap_rel
attribute [local simp] Scott1980.Neighborhood.ApproximableMap.iterMap_succ
attribute [local simp] Scott1980.Neighborhood.ApproximableMap.iterMap_zero
attribute [local simp] Scott1980.Neighborhood.ApproximableMap.mem_fixElement
attribute [local simp] Scott1980.Neighborhood.ApproximableMap.mem_toElementMap
attribute [local simp] Scott1980.Neighborhood.ApproximableMap.toElementMap_idMap
attribute [local simp] Scott1980.Neighborhood.Exercise722.capNonempty_iff_consistent
attribute [local simp] Scott1980.Neighborhood.Exercise722.catEps_accept
attribute [local simp] Scott1980.Neighborhood.Exercise722.catEps_start
attribute [local simp] Scott1980.Neighborhood.Exercise722.catEps_step_inl_none
attribute [local simp] Scott1980.Neighborhood.Exercise722.catEps_step_inl_some
attribute [local simp] Scott1980.Neighborhood.Exercise722.catEps_step_inr_none
attribute [local simp] Scott1980.Neighborhood.Exercise722.catEps_step_inr_some
attribute [local simp] Scott1980.Neighborhood.Exercise722.consistentB_iff
attribute [local simp] Scott1980.Neighborhood.Exercise722.denote_emptyExpr
attribute [local simp] Scott1980.Neighborhood.Exercise722.sigmaDFA_accepts
attribute [local simp] Scott1980.Neighborhood.NeighborhoodSystem.mem_principal


set_option autoImplicit true
namespace Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive
variable {α : Type*}
structure ComputablePresentation (V : NeighborhoodSystem α) where
  /-- The enumeration `𝒟 = {Xₙ ∣ n ∈ ℕ}`. -/
  X : ℕ → Set α
  /-- Every `Xₙ` is a neighbourhood. -/
  mem_X : ∀ n, V.mem (X n)
  /-- The enumeration is onto `𝒟`: every neighbourhood appears as some `Xₙ`. -/
  surj : ∀ {Y : Set α}, V.mem Y → ∃ n, X n = Y
  /-- **7.1(i)** — `Xₙ ∩ Xₘ = X_k` is recursively decidable in `n, m, k`. -/
  interEq_computable : RecDecidable₃ (fun n m k => X n ∩ X m = X k)
  /-- **7.1(ii)** — consistency `∃ k. X_k ⊆ Xₙ ∩ Xₘ` is recursively decidable in `n, m`. -/
  cons_computable : RecDecidable₂ (fun n m => ∃ k, X k ⊆ X n ∩ X m)
  /-- A **primitive-recursive intersection function**: an index of `Xₙ ∩ Xₘ` whenever that
  intersection is a neighbourhood (i.e. consistent). This makes explicit the operation that 7.1(i)
  is *about*: in Scott's general-recursive reading of "recursively decidable" the index can be
  recovered from `interEq_computable` by an (unbounded) search `μk. Xₙ ∩ Xₘ = X_k`, but that search
  is not *primitive* recursive; for the function-space presentation (Theorem 7.5) we need to
  *form* component intersections primitively, so we carry the function as part of the data of an
  ("acceptable") computable presentation. Off the consistent domain `inter n m` may be junk. -/
  inter : ℕ → ℕ → ℕ
  /-- The intersection function is primitive recursive (on the `Nat.pair` coding of `n, m`). -/
  inter_primrec : Nat.Primrec (fun t => inter t.unpair.1 t.unpair.2)
  /-- `inter n m` indexes `Xₙ ∩ Xₘ` whenever that intersection is consistent. -/
  inter_spec : ∀ {n m : ℕ}, (∃ k, X k ⊆ X n ∩ X m) → X (inter n m) = X n ∩ X m
  /-- A fixed index of the master neighbourhood `Δ` (used to seed finite intersections). -/
  masterIdx : ℕ
  /-- `X masterIdx = Δ`. -/
  masterIdx_spec : X masterIdx = V.master
namespace ComputablePresentation
variable {V : NeighborhoodSystem α} (P : ComputablePresentation V)
def inclShuffle (t : ℕ) : ℕ := Nat.pair t.unpair.1 (Nat.pair t.unpair.2 t.unpair.1)
def swapPair (t : ℕ) : ℕ := Nat.pair t.unpair.2 t.unpair.1
def reindexInvolutive (P : ComputablePresentation V) (φ : ℕ → ℕ)
    (hφinv : Function.Involutive φ) (hφp : Nat.Primrec φ) : ComputablePresentation V where
  X n := P.X (φ n)
  mem_X n := P.mem_X (φ n)
  surj := fun {Y} hY => by
    obtain ⟨k, hk⟩ := P.surj hY
    exact ⟨φ k, by rw [hφinv k]; exact hk⟩
  interEq_computable := by
    have hreindex : Nat.Primrec (fun t : ℕ =>
        Nat.pair (φ t.unpair.1) (Nat.pair (φ t.unpair.2.unpair.1) (φ t.unpair.2.unpair.2))) :=
      (hφp.comp Nat.Primrec.left).pair
        ((hφp.comp (Nat.Primrec.left.comp Nat.Primrec.right)).pair
          (hφp.comp (Nat.Primrec.right.comp Nat.Primrec.right)))
    refine RecDecidable.of_iff (fun t => ?_) (P.interEq_computable.comp hreindex)
    simp only [unpair_pair_fst, unpair_pair_snd]
  cons_computable := by
    have hreindex : Nat.Primrec (fun t : ℕ =>
        Nat.pair (φ t.unpair.1) (φ t.unpair.2)) :=
      (hφp.comp Nat.Primrec.left).pair (hφp.comp Nat.Primrec.right)
    refine RecDecidable.of_iff (fun t => ?_) (P.cons_computable.comp hreindex)
    simp only [unpair_pair_fst, unpair_pair_snd]
    constructor
    · rintro ⟨k, hk⟩; exact ⟨φ k, hk⟩
    · rintro ⟨k, hk⟩; exact ⟨φ k, by rwa [hφinv]⟩
  inter n m := φ (P.inter (φ n) (φ m))
  inter_primrec := by
    have hreindex : Nat.Primrec (fun t : ℕ => Nat.pair (φ t.unpair.1) (φ t.unpair.2)) :=
      (hφp.comp Nat.Primrec.left).pair (hφp.comp Nat.Primrec.right)
    exact (hφp.comp ((P.inter_primrec.comp hreindex))).of_eq
      (fun t => by simp only [unpair_pair_fst, unpair_pair_snd])
  inter_spec {n m} h := by
    show P.X (φ (φ (P.inter (φ n) (φ m)))) = P.X (φ n) ∩ P.X (φ m)
    rw [hφinv]
    obtain ⟨k, hk⟩ := h
    exact P.inter_spec ⟨φ k, hk⟩
  masterIdx := φ P.masterIdx
  masterIdx_spec := by show P.X (φ (φ P.masterIdx)) = V.master; rw [hφinv]; exact P.masterIdx_spec
end ComputablePresentation
def NeighborhoodSystem.IsEffectivelyGiven (V : NeighborhoodSystem α) : Prop :=
  Nonempty (ComputablePresentation V)
def unitPresentation : ComputablePresentation unitSys where
  X _ := Set.univ
  mem_X _ := rfl
  surj := by rintro Y rfl; exact ⟨0, rfl⟩
  interEq_computable := recDecidable_of_forall fun _ => Set.inter_self Set.univ
  cons_computable := recDecidable_of_forall fun _ =>
    ⟨0, by rw [Set.inter_self]⟩
  inter _ _ := 0
  inter_primrec := Nat.Primrec.zero
  inter_spec _ := by rw [Set.inter_self]
  masterIdx := 0
  masterIdx_spec := rfl
end Scott1980.Neighborhood


