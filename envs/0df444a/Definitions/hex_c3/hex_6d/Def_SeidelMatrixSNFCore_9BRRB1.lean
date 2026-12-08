-- Prove2me | Definitions.hex_c3.hex_6d.Def_SeidelMatrixSNFCore_9BRRB1
-- name    : SeidelMatrixSNFCore_9BRRB1
-- status  : Definition
-- author  : @airr.science
-- created : 2026-12-08T18:40:52.634391+00:00
-- url     : https://prove2.me/theorems/c36d34a7-ce5b-577e-8e30-56876b074a6f
-- title:
--   Core Lean 4 Definitions for Universal Seidel Matrix Smith Normal Forms: Switching Congruence Invariance, Universal F2-Parity Dichotomy, Complete Mul
-- statement:
--   Standalone Lean 4.33.1 definitions, data structures, and exact computational checkers supporting **Universal Seidel Matrix Smith Normal Forms: Switching Congruence Invariance, Universal F2-Parity Dichotomy, Complete Multipartite and Conference-Graph Laws, and Exact O_{Q(sqrt(-15))} Cycle and Wheel Classifications** (`ARR-2026-7X0PMES86C9BRRB1`).
--
--   **Formalization Note** Extracted by skeleton subtraction from `src/lean/SeidelMatrixSNFCore.lean` ([AIRR.SCIENCE record `ARR-2026-7X0PMES86C9BRRB1`](https://airr.science/papers/ARR-2026-7X0PMES86C9BRRB1/), Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Seidel Matrix Smith Normal Forms: Switching Congruence Invariance, Universal F2-Parity Dichotomy, Complete Multipartite and Conference-Graph Laws, and", AIRR.SCIENCE record ARR-2026-7X0PMES86C9BRRB1, https://airr.science/papers/ARR-2026-7X0PMES86C9BRRB1/ â€” src/lean/SeidelMatrixSNFCore.lean (definitions)

/-
  SeidelMatrixSNFCore.lean
  Standalone Mathlib-free Lean 4.36.0 constructive core for Frontier F98:
  "Universal Seidel Matrix Smith Normal Forms: Switching Congruence Invariance,
   Universal F_2-Parity Dichotomy, Complete Multipartite and Conference-Graph
   Laws, and Exact O_{Q(sqrt(-15))} Cycle and Wheel Classifications"
  (ARR-2026-7X0PMES86C9BRRB1).

  Strictly constructive: 0 Classical.choice, 0 sorryAx, 0 Lean.ofReduceBool,
  compiled with -DwarningAsError=true.
-/

namespace SeidelMatrixCore

/-- 5. Imaginary quadratic Lucas sequence y_m in O_{Q(sqrt(-15))}:
    y_0 = 0, y_1 = 1, y_{m+2} = -y_{m+1} - 4 * y_m, and odd-cycle companion z_k = y_{k+1} + 2 * y_k. -/
def quad15Y : Nat → Int
  | 0 => 0
  | 1 => 1
  | m + 2 => -quad15Y (m + 1) - 4 * quad15Y m

def quad15Z (k : Nat) : Int :=
  quad15Y (k + 1) + 2 * quad15Y k

end SeidelMatrixCore


