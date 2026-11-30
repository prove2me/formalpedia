-- Prove2me | Definitions.hex_3f.hex_d4.Def_FactorialHypergraph_A3Product
-- name    : FactorialHypergraph_A3Product
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T15:24:59.187335+00:00
-- url     : https://prove2.me/theorems/3fd48206-6dd9-5f50-be84-1a7935527a9c
-- title:
--   A3 Product
-- statement:
--   Definitions and structural lemmas for A3 Product, from Aakash Gurung (GrgAakash/factorial-hypergraph-auxiliary-erdos; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Factorial-residue hypergraphs and a quantitative auxiliary problem of Erdos (Problem 1059) development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/A3Product.lean

import Definitions.hex_83.hex_bb.Def_FactorialHypergraph_A3Euler
import Definitions.hex_c6.hex_a6.Def_FactorialHypergraph_MertensLower
import Definitions.hex_44.hex_22.Def_FactorialHypergraph_MertensRoots
set_option autoImplicit true
namespace FactorialHypergraph
open Finset
noncomputable def sievePrimes (m : ℕ) (z : ℝ) : Finset ℕ :=
  (Finset.range (⌊z⌋₊ + 1)).filter (fun ℓ => Nat.Prime ℓ ∧ ¬ (ℓ ∣ 10 * m))
noncomputable def sieveProduct (m : ℕ) (z : ℝ) : ℝ :=
  ∏ ℓ ∈ sievePrimes m z, (1 - (rootCount ℓ : ℝ) / (ℓ : ℝ))
end FactorialHypergraph


