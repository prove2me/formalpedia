-- Prove2me | Definitions.hex_9e.hex_46.Def_FactorialHypergraph_QuadraticRoots
-- name    : FactorialHypergraph_QuadraticRoots
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T14:25:56.492934+00:00
-- url     : https://prove2.me/theorems/9e4670c6-90f1-473d-9b39-4dd7ae426958
-- title:
--   Quadratic Roots
-- statement:
--   Definitions and structural lemmas for Quadratic Roots, from Aakash Gurung (GrgAakash/factorial-hypergraph-auxiliary-erdos; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Factorial-residue hypergraphs and a quantitative auxiliary problem of Erdos (Problem 1059) development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/QuadraticRoots.lean

import Definitions.hex_d8.hex_c5.Def_FactorialHypergraph_Definitions
set_option autoImplicit true
namespace FactorialHypergraph
open Finset
instance fact_prime_five : Fact (Nat.Prime 5) := ⟨by norm_num⟩
open scoped Classical in
/-- The set of roots of `f` in `ZMod p`; its cardinality is the quantity `ρ(p)` of the
manuscript. -/
noncomputable def rootsMod (p : ℕ) [NeZero p] : Finset (ZMod p) :=
  Finset.univ.filter (fun x : ZMod p => x ^ 2 + 3 * x + 1 = 0)
end FactorialHypergraph


