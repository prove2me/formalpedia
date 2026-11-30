-- Prove2me | Definitions.hex_1f.hex_e3.Def_FactorialHypergraph_MertensCharacter
-- name    : FactorialHypergraph_MertensCharacter
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T14:53:53.320055+00:00
-- url     : https://prove2.me/theorems/1fe34983-f42d-54dd-bf64-dd915b709194
-- title:
--   Mertens Character
-- statement:
--   Definitions and structural lemmas for Mertens Character, from Aakash Gurung (GrgAakash/factorial-hypergraph-auxiliary-erdos; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Factorial-residue hypergraphs and a quantitative auxiliary problem of Erdos (Problem 1059) development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/MertensCharacter.lean

import Definitions.hex_29.hex_b3.Def_FactorialHypergraph_MertensAux
set_option autoImplicit true
namespace FactorialHypergraph
open Finset
def chi5 (n : ℕ) : ℝ :=
  if n % 5 = 1 ∨ n % 5 = 4 then 1 else if n % 5 = 2 ∨ n % 5 = 3 then -1 else 0
noncomputable def S (N : ℕ) : ℝ := ∑ n ∈ Finset.Icc 1 N, chi5 n / n
noncomputable def T (N : ℕ) : ℝ := ∑ n ∈ Finset.Icc 1 N, chi5 n * Real.log n / n
noncomputable def U (N : ℕ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 N, chi5 n * ArithmeticFunction.vonMangoldt n / n
end FactorialHypergraph


