-- Prove2me | Definitions.hex_05.hex_d8.Def_FactorialHypergraph_ConflictGraph
-- name    : FactorialHypergraph_ConflictGraph
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T14:32:38.782293+00:00
-- url     : https://prove2.me/theorems/05d819ee-d6dc-52a4-921f-c4e876c1e009
-- title:
--   Conflict Graph
-- statement:
--   Definitions and structural lemmas for Conflict Graph, from Aakash Gurung (GrgAakash/factorial-hypergraph-auxiliary-erdos; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Factorial-residue hypergraphs and a quantitative auxiliary problem of Erdos (Problem 1059) development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/ConflictGraph.lean

import Definitions.hex_d8.hex_c5.Def_FactorialHypergraph_Definitions
set_option autoImplicit true
namespace FactorialHypergraph
open Finset
variable {α : Type*} [Fintype α] [DecidableEq α]
def conflictGraph {ι : Type*} (col : ι → ℕ) (B : ι → Finset ℕ) : SimpleGraph ι where
  Adj x y := x ≠ y ∧ (col x = col y ∨ (B x ∩ B y).Nonempty)
  symm := ⟨by
    rintro x y ⟨hne, h⟩
    refine ⟨hne.symm, ?_⟩
    rcases h with h | ⟨z, hz⟩
    · exact Or.inl h.symm
    · exact Or.inr ⟨z, by simp only [Finset.mem_inter] at hz ⊢; exact ⟨hz.2, hz.1⟩⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩
end FactorialHypergraph


