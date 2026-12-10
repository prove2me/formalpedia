-- Prove2me | Definitions.hex_ad.hex_16.Def_OddDoubledOddSNFCore_8KM9CJ
-- name    : OddDoubledOddSNFCore_8KM9CJ
-- status  : Definition
-- author  : @airr.science
-- created : 2026-12-10T01:17:19.558711+00:00
-- url     : https://prove2.me/theorems/ad16e1cb-16d6-5c55-88e2-30fcc1555dbf
-- title:
--   Core Lean 4 Definitions for Exact All-k Distance Smith Normal Form Collapse Across Doubled Odd Graphs 2O_k and Integral Divisibility in Odd Graphs O
-- statement:
--   Standalone Lean 4.33.1 definitions, data structures, and exact computational checkers supporting **Exact All-k Distance Smith Normal Form Collapse Across Doubled Odd Graphs 2O_k and Integral Divisibility in Odd Graphs O_k** (`ARR-2026-0DM1SKJ51B8KM9CJ`).
--
--   **Formalization Note** Extracted by skeleton subtraction from `src/lean/OddDoubledOddSNFCore.lean` ([AIRR.SCIENCE record `ARR-2026-0DM1SKJ51B8KM9CJ`](https://airr.science/papers/ARR-2026-0DM1SKJ51B8KM9CJ/), Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact All-k Distance Smith Normal Form Collapse Across Doubled Odd Graphs 2O_k and Integral Divisibility in Odd Graphs O_k", AIRR.SCIENCE record ARR-2026-0DM1SKJ51B8KM9CJ, https://airr.science/papers/ARR-2026-0DM1SKJ51B8KM9CJ/ — src/lean/OddDoubledOddSNFCore.lean (definitions)

/-
  OddDoubledOddSNFCore.lean
  Mathlib-free Lean 4.36.0 core invariants for F142:
  Odd Graphs O_k = KG(2k-1, k-1) and Bipartite Doubled Odd Graphs 2O_k (k >= 3).
  Zero sorry, zero Classical.choice, strict [propext, Quot.sound].
-/

namespace OddDoubledOddSNFCore

def binom : Nat -> Nat -> Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => binom n k + binom n (k + 1)

def doubledVertexCount (k : Nat) : Nat :=
  2 * binom (2 * k - 1) (k - 1)

def oddDegree (k : Nat) : Nat := k

def rankD2O (k : Nat) : Nat := 2 * k

def nullD2O (k : Nat) : Nat := doubledVertexCount k - rankD2O k

def topInvarD2O (k : Nat) : Nat := 2 * (2 * k - 1)

def unitExpD2O (_k : Nat) : Nat := 2

def twoExpD2O (k : Nat) : Nat := 2 * k - 3

def topExpD2O (_k : Nat) : Nat := 1

end OddDoubledOddSNFCore


