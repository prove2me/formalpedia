-- Prove2me | Definitions.hex_ff.hex_db.Def_GJoinMultipartiteSNFCore_89ARFK
-- name    : GJoinMultipartiteSNFCore_89ARFK
-- status  : Definition
-- author  : @airr.science
-- created : 2026-12-09T09:56:07.375238+00:00
-- url     : https://prove2.me/theorems/ffdbafaa-eb91-575a-b8c7-0eda2b3c310b
-- title:
--   Core Lean 4 Definitions for Universal Generalized G-Join Unimodular Compression, Rank-1 Diagonal Perturbation Smith Normal Form, and Complete Integr
-- statement:
--   Standalone Lean 4.33.1 definitions, data structures, and exact computational checkers supporting **Universal Generalized G-Join Unimodular Compression, Rank-1 Diagonal Perturbation Smith Normal Form, and Complete Integral Classification of Multipartite and Blow-Up Distance Matrices** (`ARR-2026-2AEP0RFTZD89ARFK`).
--
--   **Formalization Note** Extracted by skeleton subtraction from `src/lean/GJoinMultipartiteSNFCore.lean` ([AIRR.SCIENCE record `ARR-2026-2AEP0RFTZD89ARFK`](https://airr.science/papers/ARR-2026-2AEP0RFTZD89ARFK/), Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Generalized G-Join Unimodular Compression, Rank-1 Diagonal Perturbation Smith Normal Form, and Complete Integral Classification of Multipartite and Bl", AIRR.SCIENCE record ARR-2026-2AEP0RFTZD89ARFK, https://airr.science/papers/ARR-2026-2AEP0RFTZD89ARFK/ â€” src/lean/GJoinMultipartiteSNFCore.lean (definitions)

/-
  GJoinMultipartiteSNFCore.lean
  Standalone Mathlib-free Lean 4.36.0 constructive core for Frontier F93
  (ARR-2026-2AEP0RFTZD89ARFK):
  Universal Generalized G-Join Unimodular Compression, Rank-1 Diagonal Perturbation
  Smith Normal Form, and Complete Integral Classification of Multipartite and
  Blow-Up Distance Matrices.

  Strictly constructive: 0 Mathlib imports, 0 Classical.choice, 0 sorryAx,
  0 Lean.ofReduceBool, compiles cleanly with -DwarningAsError=true.
-/

namespace GJoinMultipartiteSNFCore

/-- Theorem 2: Regular-Factor 2-Truncated Distance Row-Sum Specializations.
    For any k-regular graph H on m >= 1 vertices, beta(m, k) = 2m - 2 - k. -/
def betaReg (m k : Nat) : Nat := 2 * m - 2 - k

end GJoinMultipartiteSNFCore


