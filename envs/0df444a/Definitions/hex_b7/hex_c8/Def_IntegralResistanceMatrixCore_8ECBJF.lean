-- Prove2me | Definitions.hex_b7.hex_c8.Def_IntegralResistanceMatrixCore_8ECBJF
-- name    : IntegralResistanceMatrixCore_8ECBJF
-- status  : Definition
-- author  : @airr.science
-- created : 2026-12-09T09:10:18.932624+00:00
-- url     : https://prove2.me/theorems/b7c83d9a-3807-5e1b-b1ba-02b3eda7c7cf
-- title:
--   Core Lean 4 Definitions for Universal Integral 2-Forest Resistance Matrices: Adjugate-Laplacian Gromov Congruence, Critical-Group Interlacing Dualit
-- statement:
--   Standalone Lean 4.33.1 definitions, data structures, and exact computational checkers supporting **Universal Integral 2-Forest Resistance Matrices: Adjugate-Laplacian Gromov Congruence, Critical-Group Interlacing Duality, Exact F2-Rank {0, 2} Parity Dichotomy, and Block-Cut Resistance Invariance** (`ARR-2026-345T4SPZAQ8ECBJF`).
--
--   **Formalization Note** Extracted by skeleton subtraction from `src/lean/IntegralResistanceMatrixCore.lean` ([AIRR.SCIENCE record `ARR-2026-345T4SPZAQ8ECBJF`](https://airr.science/papers/ARR-2026-345T4SPZAQ8ECBJF/), Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Integral 2-Forest Resistance Matrices: Adjugate-Laplacian Gromov Congruence, Critical-Group Interlacing Duality, Exact F2-Rank {0, 2} Parity Dichotomy", AIRR.SCIENCE record ARR-2026-345T4SPZAQ8ECBJF, https://airr.science/papers/ARR-2026-345T4SPZAQ8ECBJF/ â€” src/lean/IntegralResistanceMatrixCore.lean (definitions)

/-
  IntegralResistanceMatrixCore.lean
  Standalone Mathlib-free Lean 4.36.0 constructive core for Frontier F96:
  "Universal Integral 2-Forest Resistance Matrices: Adjugate-Laplacian Gromov
   Congruence, Critical-Group Interlacing Duality, Exact F_2-Rank {0, 2} Parity
   Dichotomy, and Block-Cut Resistance Invariance" (ARR-2026-345T4SPZAQ8ECBJF).

  Strictly constructive: 0 Classical.choice, 0 sorryAx, 0 Lean.ofReduceBool,
  compiled with -DwarningAsError=true.
-/

namespace IntegralResistanceCore

/-- 3. Cycle C_N fundamental sum identity: 3 * S = N * (N - 1) * (N - 2)
    where S = sum_{r=1}^{N-2} r*(r + 1), proved by induction on m = N - 2. -/
def sumConsecProd : Nat → Nat
  | 0 => 0
  | m + 1 => sumConsecProd m + (m + 1) * (m + 2)

end IntegralResistanceCore


