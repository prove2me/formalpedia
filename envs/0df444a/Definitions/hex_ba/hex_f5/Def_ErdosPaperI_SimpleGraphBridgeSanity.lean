-- Prove2me | Definitions.hex_ba.hex_f5.Def_ErdosPaperI_SimpleGraphBridgeSanity
-- name    : ErdosPaperI_SimpleGraphBridgeSanity
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T03:05:57.473168+00:00
-- url     : https://prove2.me/theorems/baf57d53-84f8-5848-9fe0-6ac1ccf057cc
-- title:
--   Simple Graph Bridge Sanity
-- statement:
--   Definitions and structural lemmas for Simple Graph Bridge Sanity, from Juan Pablo Traverso Gianini (jtraverso/erdos81-fractional-split-profiles; see pinned Apache-2.0 LICENSE and source headers)'s pinned Fractional triangle packings in split graphs (Erdos Problem 81, Paper I) and finite LP duality development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/jtraverso/erdos81-fractional-split-profiles/blob/f8690bcba57bddc5deefd8626f5b07e0d63e6086/ErdosPaperI/SimpleGraphBridgeSanity.lean

module
public import Mathlib
public import Definitions.hex_ec.hex_21.Def_ErdosPaperI_SimpleGraphBridge
public import Theorems.hex_83.hex_1e.Thm_PaperI_split_main

set_option autoImplicit true
@[expose] public section
@[expose] public section
namespace PaperI.Sanity
open Finset
def eK3 : Fin 3 ⊕ Fin 0 ≃ Fin 3 := finSumFinEquiv
theorem K3_isSplit : IsSplit (⊤ : SimpleGraph (Fin 3)) :=
  ⟨{ clique := Set.univ, independent := ∅,
     isClique := fun _ _ _ _ h => (SimpleGraph.top_adj _ _).mpr h,
     isIndepSet := Set.pairwise_empty _,
     disjoint := Set.disjoint_empty _,
     cover := Set.union_empty _ }⟩
example : ((⊤ : SimpleGraph (Fin 3)).edgeFinset.card : ℝ) -
    2 * fracPackingNumber (⊤ : SimpleGraph (Fin 3)) ≤
      (Fintype.card (Fin 3) : ℝ) ^ 2 / 6 + (Fintype.card (Fin 3) : ℝ) / 2 :=
  split_main _ K3_isSplit
def star : SimpleGraph (Fin 4) := SimpleGraph.fromRel fun a _ => a = 0
instance : DecidableRel star.Adj := fun a b =>
  decidable_of_iff (a ≠ b ∧ (a = 0 ∨ b = 0)) (by rw [star, SimpleGraph.fromRel_adj])
def eStar : Fin 1 ⊕ Fin 3 ≃ Fin 4 := finSumFinEquiv
def eEmpty : Fin 0 ⊕ Fin 2 ≃ Fin 2 := finSumFinEquiv
end PaperI.Sanity


