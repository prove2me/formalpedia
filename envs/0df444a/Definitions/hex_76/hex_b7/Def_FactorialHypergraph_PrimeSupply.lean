-- Prove2me | Definitions.hex_76.hex_b7.Def_FactorialHypergraph_PrimeSupply
-- name    : FactorialHypergraph_PrimeSupply
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T14:33:36.607708+00:00
-- url     : https://prove2.me/theorems/76b715fe-2441-45d7-b6ac-6ede5c7d040f
-- title:
--   Prime Supply
-- statement:
--   Definitions and structural lemmas for Prime Supply, from Aakash Gurung (GrgAakash/factorial-hypergraph-auxiliary-erdos; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Factorial-residue hypergraphs and a quantitative auxiliary problem of Erdos (Problem 1059) development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/PrimeSupply.lean

import Definitions.hex_70.hex_1f.Def_FactorialHypergraph_AnalyticInputs
set_option autoImplicit true
namespace FactorialHypergraph
open Finset
def piCard (B : ℕ) : ℕ := ((Finset.range (B + 1)).filter Nat.Prime).card
end FactorialHypergraph


