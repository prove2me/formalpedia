-- Prove2me | Definitions.hex_e0.hex_b0.Def_NBCMatroid
-- name    : NBCMatroid
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-29T18:15:27.36207+00:00
-- url     : https://prove2.me/theorems/e0b0e5ba-79d5-5de6-84d4-71ddc3867524
-- title:
--   NBCMatroid
-- statement:
--   Definitions and structural lemmas for NBCMatroid, from ukiyois (ukiyois/hs-virial-nbc-identity; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Hard-sphere Mayer no-broken-circuit volume identity and 3D fork-packing bound development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/NBCMatroid.lean

import Mathlib.Combinatorics.Matroid.Circuit
import Mathlib.Combinatorics.Matroid.Rank.Finite
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Max
set_option autoImplicit true
namespace HsVirial
open Set
open scoped BigOperators
variable {α : Type*} [Fintype α] [DecidableEq α] [LinearOrder α]
noncomputable def matroidGround (M : Matroid α) : Finset α := by
  classical
  exact Finset.univ.filter (fun e => e ∈ M.E)
omit [DecidableEq α] [LinearOrder α] in
lemma mem_matroidGround (M : Matroid α) (e : α) :
    e ∈ matroidGround M ↔ e ∈ M.E := by
  simp [matroidGround]
def IsNBCandidate (M : Matroid α) (A : Finset α) (e : α) : Prop :=
  ∃ C : Finset α,
    M.IsCircuit (C : Set α) ∧
    e ∈ C ∧
    (∀ f ∈ C, f ≤ e) ∧
    ((C.erase e : Finset α) : Set α) ⊆ (A : Set α)
noncomputable def nbcCandidates (M : Matroid α) (A : Finset α) : Finset α := by
  classical
  exact (matroidGround M).filter (IsNBCandidate M A)
def IsNBCBad (M : Matroid α) (A : Finset α) : Prop :=
  Finset.Nonempty (nbcCandidates M A)
lemma nbcCandidate_mem_ground {M : Matroid α} {A : Finset α} {e : α}
    (h : IsNBCandidate M A e) : e ∈ matroidGround M := by
  rcases h with ⟨C, hC, heC, _, _⟩
  apply (mem_matroidGround M e).2
  exact hC.subset_ground (by simpa using heC)
lemma mem_nbcCandidates {M : Matroid α} {A : Finset α} {e : α} :
    e ∈ nbcCandidates M A ↔ e ∈ matroidGround M ∧ IsNBCandidate M A e := by
  classical
  simp [nbcCandidates]
noncomputable def leastNBCandidate (M : Matroid α) (A : Finset α)
    (h : IsNBCBad M A) : α :=
  (nbcCandidates M A).min' h
lemma leastNBCandidate_mem {M : Matroid α} {A : Finset α}
    (h : IsNBCBad M A) :
    leastNBCandidate M A h ∈ nbcCandidates M A := by
  exact Finset.min'_mem _ _
lemma leastNBCandidate_isCandidate {M : Matroid α} {A : Finset α}
    (h : IsNBCBad M A) :
    IsNBCandidate M A (leastNBCandidate M A h) := by
  exact (mem_nbcCandidates.mp (leastNBCandidate_mem h)).2
def toggleEdge (A : Finset α) (e : α) : Finset α :=
  if e ∈ A then A.erase e else insert e A
omit [Fintype α] in
lemma candidate_toggleEdge {M : Matroid α} {A : Finset α} {e : α}
    (h : IsNBCandidate M A e) :
    IsNBCandidate M (toggleEdge A e) e := by
  rcases h with ⟨C, hC, heC, hmax, hsub⟩
  refine ⟨C, hC, heC, hmax, ?_⟩
  intro x hx
  have hxA : x ∈ A := hsub hx
  have hxe : x ≠ e := by
    intro hxe
    subst x
    exact (Finset.ne_of_mem_erase hx) rfl
  by_cases heA : e ∈ A
  · simp [toggleEdge, heA, hxe, hxA]
  · simp [toggleEdge, heA, hxA]
def matroidParitySign : Nat -> Int
  | 0 => 1
  | n + 1 => -matroidParitySign n
noncomputable def spanningSubsets (M : Matroid α) : Finset (Finset α) := by
  classical
  exact (matroidGround M).powerset.filter (fun A => M.Spanning (A : Set α))
noncomputable def badSpanningSubsets (M : Matroid α) : Finset (Finset α) := by
  classical
  exact (spanningSubsets M).filter (IsNBCBad M)
noncomputable def baseSubsets (M : Matroid α) : Finset (Finset α) := by
  classical
  exact (matroidGround M).powerset.filter (fun A => M.IsBase (A : Set α))
omit [DecidableEq α] [LinearOrder α] in
lemma mem_spanningSubsets {M : Matroid α} {A : Finset α}
    (hA : A ∈ spanningSubsets M) : M.Spanning (A : Set α) := by
  classical
  exact (Finset.mem_filter.mp hA).2
lemma mem_badSpanningSubsets {M : Matroid α} {A : Finset α}
    (hA : A ∈ badSpanningSubsets M) :
    M.Spanning (A : Set α) ∧ IsNBCBad M A := by
  classical
  exact ⟨mem_spanningSubsets (Finset.mem_filter.mp hA).1,
    (Finset.mem_filter.mp hA).2⟩
noncomputable def nbcBaseSubsets (M : Matroid α) : Finset (Finset α) := by
  classical
  exact (spanningSubsets M).filter (fun A => ¬IsNBCBad M A)
noncomputable def signedSpanningSum (M : Matroid α) : Int :=
  ∑ A ∈ spanningSubsets M, matroidParitySign A.card
noncomputable def signedNBCSum (M : Matroid α) : Int :=
  ∑ A ∈ nbcBaseSubsets M, matroidParitySign A.card
end HsVirial


