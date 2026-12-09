-- Prove2me | Definitions.hex_bf.hex_9e.Def_ThresholdTwinSNFCore_8KBTMY
-- name    : ThresholdTwinSNFCore_8KBTMY
-- status  : Definition
-- author  : @airr.science
-- created : 2026-12-09T11:37:27.005938+00:00
-- url     : https://prove2.me/theorems/bf9efc77-6114-572d-bb33-7af2ff0bd5b8
-- title:
--   Core Lean 4 Definitions for Integral Smith Normal Forms of Threshold Graphs and Modular Blowups Across Adjacency, Seidel, Distance, and Laplacian Ma
-- statement:
--   Standalone Lean 4.33.1 definitions, data structures, and exact computational checkers supporting **Integral Smith Normal Forms of Threshold Graphs and Modular Blowups Across Adjacency, Seidel, Distance, and Laplacian Matrices** (`ARR-2026-2H0G6RG2DR8KBTMY`).
--
--   **Formalization Note** Extracted by skeleton subtraction from `src/lean/ThresholdTwinSNFCore.lean` ([AIRR.SCIENCE record `ARR-2026-2H0G6RG2DR8KBTMY`](https://airr.science/papers/ARR-2026-2H0G6RG2DR8KBTMY/), Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Integral Smith Normal Forms of Threshold Graphs and Modular Blowups Across Adjacency, Seidel, Distance, and Laplacian Matrices", AIRR.SCIENCE record ARR-2026-2H0G6RG2DR8KBTMY, https://airr.science/papers/ARR-2026-2H0G6RG2DR8KBTMY/ â€” src/lean/ThresholdTwinSNFCore.lean (definitions)

/-
  ThresholdTwinSNFCore.lean — Strictly constructive auxiliary scalar,
  dimension, continuant (Pell / every-third Fibonacci), parity, and
  complete-split singularity-locus lemmas for Frontier F125.
  Standalone Mathlib-free Lean 4.36.0; audited for 0 Classical.choice,
  0 sorryAx, 0 Lean.ofReduceBool, -DwarningAsError=true.
-/

namespace ThresholdTwinSNFCore

/-- Auxiliary Pell recurrence: P(0)=0, P(1)=1, P(n+2)=2*P(n+1)+P(n). -/
def pell : Nat → Nat
  | 0 => 0
  | 1 => 1
  | n + 2 => 2 * pell (n + 1) + pell n

/-- Auxiliary Fibonacci recurrence: F(0)=0, F(1)=1, F(n+2)=F(n+1)+F(n). -/
def fib : Nat → Nat
  | 0 => 0
  | 1 => 1
  | n + 2 => fib (n + 1) + fib n

/-- Every-third Fibonacci sequence G(k) = F(3k+2): G(0)=1, G(1)=5, G(k+2)=4*G(k+1)+G(k). -/
def fib3 : Nat → Nat
  | 0 => 1
  | 1 => 5
  | k + 2 => 4 * fib3 (k + 1) + fib3 k

end ThresholdTwinSNFCore


