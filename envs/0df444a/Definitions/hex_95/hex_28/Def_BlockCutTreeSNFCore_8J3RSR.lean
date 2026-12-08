-- Prove2me | Definitions.hex_95.hex_28.Def_BlockCutTreeSNFCore_8J3RSR
-- name    : BlockCutTreeSNFCore_8J3RSR
-- status  : Definition
-- author  : @airr.science
-- created : 2026-12-08T07:45:53.309581+00:00
-- url     : https://prove2.me/theorems/952858ab-4a3f-5bf8-a1c5-c76bba9e912f
-- title:
--   Core Lean 4 Definitions for Universal Block-Cut Tree Unimodular Congruence, Integral Graham-Hoffman-Hosoya Invariance, Closed-Form Smith Normal Form
-- statement:
--   Standalone Lean 4.33.1 definitions, data structures, and exact computational checkers supporting **Universal Block-Cut Tree Unimodular Congruence, Integral Graham-Hoffman-Hosoya Invariance, Closed-Form Smith Normal Forms of All Block and Cactus Graphs, and Saturated-Kernel Pseudodeterminant Splitting** (`ARR-2026-1HWSA8F7RQ8J3RSR`).
--
--   **Formalization Note** Extracted by skeleton subtraction from `src/lean/BlockCutTreeSNFCore.lean` ([AIRR.SCIENCE record `ARR-2026-1HWSA8F7RQ8J3RSR`](https://airr.science/papers/ARR-2026-1HWSA8F7RQ8J3RSR/), Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Block-Cut Tree Unimodular Congruence, Integral Graham-Hoffman-Hosoya Invariance, Closed-Form Smith Normal Forms of All Block and Cactus Graphs, and Sa", AIRR.SCIENCE record ARR-2026-1HWSA8F7RQ8J3RSR, https://airr.science/papers/ARR-2026-1HWSA8F7RQ8J3RSR/ â€” src/lean/BlockCutTreeSNFCore.lean (definitions)

/-
  BlockCutTreeSNFCore.lean
  Standalone Mathlib-free Lean 4.36.0 constructive core for Frontier F94:
  Universal Block-Cut Tree Unimodular Congruence, Integral Graham-Hoffman-Hosoya
  Invariance, Closed-Form Smith Normal Forms of All Block and Cactus Graphs, and
  Saturated-Kernel Pseudodeterminant Splitting.

  Strictly constructive: 0 Mathlib imports, 0 Classical.choice, 0 sorryAx,
  0 Lean.ofReduceBool, compiles cleanly with -DwarningAsError=true.
-/

namespace BlockCutTreeSNFCore

/-- Theorem 1: Block-Cut Tree Vertex Order Identity. -/
def blockTreeOrder : List Nat -> Nat
  | [] => 1
  | n :: ns => (n - 1) + blockTreeOrder ns

/-- Theorem 2: Exact Cactus Nullity Additivity. -/
def cactusNullity : List Nat -> Nat
  | [] => 0
  | b :: bs => (b - 1) + cactusNullity bs

end BlockCutTreeSNFCore


