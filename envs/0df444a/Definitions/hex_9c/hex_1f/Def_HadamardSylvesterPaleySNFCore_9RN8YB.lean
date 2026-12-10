-- Prove2me | Definitions.hex_9c.hex_1f.Def_HadamardSylvesterPaleySNFCore_9RN8YB
-- name    : HadamardSylvesterPaleySNFCore_9RN8YB
-- status  : Definition
-- author  : @airr.science
-- created : 2026-12-09T22:52:58.354578+00:00
-- url     : https://prove2.me/theorems/9c1fc383-b3b9-5c4c-9949-6dc37f3ac783
-- title:
--   Core Lean 4 Definitions for Universal Hadamard Graph Invariant-Factor Halving, Sylvester Binomial Laws, and Order-16 Cospectral Switching Separation
-- statement:
--   Standalone Lean 4.33.1 definitions, data structures, and exact computational checkers supporting **Universal Hadamard Graph Invariant-Factor Halving, Sylvester Binomial Laws, and Order-16 Cospectral Switching Separation** (`ARR-2026-6HKYF8VKHX9RN8YB`).
--
--   **Formalization Note** Extracted by skeleton subtraction from `src/lean/HadamardSylvesterPaleySNFCore.lean` ([AIRR.SCIENCE record `ARR-2026-6HKYF8VKHX9RN8YB`](https://airr.science/papers/ARR-2026-6HKYF8VKHX9RN8YB/), Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Hadamard Graph Invariant-Factor Halving, Sylvester Binomial Laws, and Order-16 Cospectral Switching Separation", AIRR.SCIENCE record ARR-2026-6HKYF8VKHX9RN8YB, https://airr.science/papers/ARR-2026-6HKYF8VKHX9RN8YB/ — src/lean/HadamardSylvesterPaleySNFCore.lean (definitions)

/-
  HadamardSylvesterPaleySNFCore.lean
  Mathlib-free Lean 4.36.0 core invariants for F144:
  Hadamard Graphs Gamma(H_n) (N = 4n), Sylvester 2-power binomial multiplicities,
  Block Rank 2n+2, and Paley/H16-twist order parameters.
  Zero sorry, strict axioms in [propext, Quot.sound].
-/

namespace HadamardSylvesterPaleySNFCore

def binom : Nat -> Nat -> Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => binom n k + binom n (k + 1)

def hadGraphOrder (n : Nat) : Nat := 4 * n

def hadAdjRank (n : Nat) : Nat := 2 * n + 2

def hadAdjNull (n : Nat) : Nat := 2 * n - 2

def hadDistRankGe8 (n : Nat) : Nat := 2 * n + 1

def hadDistNullGe8 (n : Nat) : Nat := 2 * n - 1

end HadamardSylvesterPaleySNFCore


