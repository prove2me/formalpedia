-- Prove2me | Definitions.hex_a8.hex_0e.Def_FactorialHypergraph_MertensSecond
-- name    : FactorialHypergraph_MertensSecond
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T14:59:40.333133+00:00
-- url     : https://prove2.me/theorems/a80e4bac-f1ba-52db-b495-fbd06859c960
-- title:
--   Mertens Second
-- statement:
--   Definitions and structural lemmas for Mertens Second, from Aakash Gurung (GrgAakash/factorial-hypergraph-auxiliary-erdos; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Factorial-residue hypergraphs and a quantitative auxiliary problem of Erdos (Problem 1059) development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/MertensSecond.lean

import Definitions.hex_1f.hex_e3.Def_FactorialHypergraph_MertensCharacter
set_option autoImplicit true
namespace FactorialHypergraph
open Finset ArithmeticFunction
noncomputable def primeLogSum (N : ℕ) : ℝ := ∑ p ∈ primesLE N, Real.log p / p
noncomputable def primeChiLogSum (N : ℕ) : ℝ := ∑ p ∈ primesLE N, chi5 p * Real.log p / p
noncomputable def invLog (n : ℕ) : ℝ := 1 / Real.log n
noncomputable def cPrime (n : ℕ) : ℝ := if n.Prime then Real.log n / n else 0
noncomputable def cChi (n : ℕ) : ℝ := if n.Prime then chi5 n * Real.log n / n else 0
end FactorialHypergraph


