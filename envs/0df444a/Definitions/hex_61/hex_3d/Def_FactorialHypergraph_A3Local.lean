-- Prove2me | Definitions.hex_61.hex_3d.Def_FactorialHypergraph_A3Local
-- name    : FactorialHypergraph_A3Local
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T15:18:40.534286+00:00
-- url     : https://prove2.me/theorems/613daae7-e55c-5772-84fc-2a3489e8b2c2
-- title:
--   A3 Local
-- statement:
--   Definitions and structural lemmas for A3 Local, from Aakash Gurung (GrgAakash/factorial-hypergraph-auxiliary-erdos; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Factorial-residue hypergraphs and a quantitative auxiliary problem of Erdos (Problem 1059) development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/A3Local.lean

import Definitions.hex_25.hex_e6.Def_FactorialHypergraph_A3Roots
set_option autoImplicit true
namespace FactorialHypergraph
open Finset
def Tset (L m a : ℕ) : Finset ℕ :=
  (Finset.range (L + 1)).filter (fun t => 1 ≤ a + m * t ∧ a + m * t ≤ L)
def Gpoly (m a t : ℕ) : ℕ := fq (a + m * t) / m
end FactorialHypergraph


