-- Prove2me | Definitions.hex_25.hex_e6.Def_FactorialHypergraph_A3Roots
-- name    : FactorialHypergraph_A3Roots
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T15:13:28.229108+00:00
-- url     : https://prove2.me/theorems/25e61489-8e60-5da5-a1f3-48a83115d802
-- title:
--   A3 Roots
-- statement:
--   Definitions and structural lemmas for A3 Roots, from Aakash Gurung (GrgAakash/factorial-hypergraph-auxiliary-erdos; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Factorial-residue hypergraphs and a quantitative auxiliary problem of Erdos (Problem 1059) development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/A3Roots.lean

import Definitions.hex_47.hex_5c.Def_FactorialHypergraph_A3Mertens
import Definitions.hex_9e.hex_46.Def_FactorialHypergraph_QuadraticRoots
import Definitions.hex_44.hex_22.Def_FactorialHypergraph_MertensRoots
set_option autoImplicit true
namespace FactorialHypergraph
open Finset
noncomputable def hFactor (m : ℕ) : ℝ :=
  ∏ p ∈ m.primeFactors with (p % 5 = 1 ∨ p % 5 = 4), (1 - 2 / (p : ℝ))⁻¹
noncomputable def gLoc (p : ℕ) : ℝ :=
  if p % 5 = 1 ∨ p % 5 = 4 then 2 * (p : ℝ) / ((p : ℝ) - 2) else if p = 5 then 1 else 0
noncomputable def gMaj (m : ℕ) : ℝ := ∏ p ∈ m.primeFactors, gLoc p
end FactorialHypergraph


