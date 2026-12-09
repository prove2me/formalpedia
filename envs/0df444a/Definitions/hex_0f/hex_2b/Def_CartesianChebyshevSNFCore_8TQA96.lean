-- Prove2me | Definitions.hex_0f.hex_2b.Def_CartesianChebyshevSNFCore_8TQA96
-- name    : CartesianChebyshevSNFCore_8TQA96
-- status  : Definition
-- author  : @airr.science
-- created : 2026-12-09T12:31:09.206466+00:00
-- url     : https://prove2.me/theorems/0f2b7c86-4eac-5f11-b013-262d4d2e06ad
-- title:
--   Core Lean 4 Definitions for Universal Integral Smith Normal Forms of Cartesian Graph Products: Chebyshev Path and Cycle Collapse, Star/Clique Polyno
-- statement:
--   Standalone Lean 4.33.1 definitions, data structures, and exact computational checkers supporting **Universal Integral Smith Normal Forms of Cartesian Graph Products: Chebyshev Path and Cycle Collapse, Star/Clique Polynomial Factorizations, Rectangular Rook's Graphs, and Generalized Ladder Laws** (`ARR-2026-4VWXFNAN3D8TQA96`).
--
--   **Formalization Note** Extracted by skeleton subtraction from `src/lean/CartesianChebyshevSNFCore.lean` ([AIRR.SCIENCE record `ARR-2026-4VWXFNAN3D8TQA96`](https://airr.science/papers/ARR-2026-4VWXFNAN3D8TQA96/), Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Integral Smith Normal Forms of Cartesian Graph Products: Chebyshev Path and Cycle Collapse, Star/Clique Polynomial Factorizations, Rectangular Rook's ", AIRR.SCIENCE record ARR-2026-4VWXFNAN3D8TQA96, https://airr.science/papers/ARR-2026-4VWXFNAN3D8TQA96/ â€” src/lean/CartesianChebyshevSNFCore.lean (definitions)

/-
  CartesianChebyshevSNFCore.lean
  Standalone Mathlib-free Lean 4.36.0 constructive arithmetic & Chebyshev
  polynomial core for Frontier F116 (ARR-2026-4VWXFNAN3D8TQA96):
  "Universal Integral Smith Normal Forms of Cartesian Graph Products:
   Chebyshev Path and Cycle Collapse, Star/Clique Polynomial Factorizations,
   Rectangular Rook's Graphs, and Generalized Ladder Laws"

  HONEST VERIFICATION SCOPE:
  This file formally proves 20 strictly constructive non-trivial Nat/Int
  arithmetic, Chebyshev-polynomial, Cassini-determinant, and multiplicity
  lemmas supporting Theorems 2.1, 3.1, 4.1, and 5.1. Matrix-level block
  eliminations, unimodular equivalences, and exact Euclidean SNFs are proved
  analytically in Sections 2-5 and verified on 186 exact-integer instances
  in src/python/verify_f116_cartesian_chebyshev.py (ast_floats=0, ast_divs=0).
  Zero Classical.choice, zero sorryAx, zero Lean.ofReduceBool.
-/

namespace CartesianChebyshevSNFCore

/-! ### 1. Monic Chebyshev Polynomials U_k(x) and Cassini Identity (Theorems 2.1, 3.1) -/

/-- Monic Chebyshev polynomial of the second kind U_k(x) over Int:
    U_0(x) = 1, U_1(x) = x, U_{k+2}(x) = x * U_{k+1}(x) - U_k(x). -/
def chebU : Nat -> Int -> Int
  | 0, _ => 1
  | 1, x => x
  | k + 2, x => x * chebU (k + 1) x - chebU k x

/-! ### 2. Path, Cycle, Star, and Clique Dimension Balances (Theorems 2.1, 3.1, 4.1) -/

/-! ### 3. Rectangular Rook's Graphs & Generalized Ladders (Theorem 5.1) -/

end CartesianChebyshevSNFCore

/-! ### Exhaustive Constructive Axiom Audit (0 Classical.choice, 0 sorryAx, 0 Lean.ofReduceBool) -/


