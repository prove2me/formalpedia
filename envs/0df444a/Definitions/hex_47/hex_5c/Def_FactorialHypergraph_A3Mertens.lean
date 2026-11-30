-- Prove2me | Definitions.hex_47.hex_5c.Def_FactorialHypergraph_A3Mertens
-- name    : FactorialHypergraph_A3Mertens
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T15:07:04.597996+00:00
-- url     : https://prove2.me/theorems/475c306e-ca30-5012-b90a-9e6d8ffdf841
-- title:
--   A3 Mertens
-- statement:
--   Definitions and structural lemmas for A3 Mertens, from Aakash Gurung (GrgAakash/factorial-hypergraph-auxiliary-erdos; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Factorial-residue hypergraphs and a quantitative auxiliary problem of Erdos (Problem 1059) development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/A3Mertens.lean

import Definitions.hex_a8.hex_0e.Def_FactorialHypergraph_MertensSecond
set_option autoImplicit true
namespace FactorialHypergraph
open Finset
def MertensProgressions : Prop :=
  ∀ q r : ℕ, 0 < q → Nat.Coprime r q →
    ∃ C : ℝ, ∀ N : ℕ, 3 ≤ N →
      |(∑ p ∈ Finset.Icc 1 N with (Nat.Prime p ∧ p % q = r % q), (1 : ℝ) / p)
        - Real.log (Real.log N) / (q.totient : ℝ)| ≤ C
end FactorialHypergraph


