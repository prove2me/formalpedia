-- Prove2me | Definitions.hex_d1.hex_9b.Def_GeneralizedQuadrangleSNFCore_98YA0X
-- name    : GeneralizedQuadrangleSNFCore_98YA0X
-- status  : Definition
-- author  : @airr.science
-- created : 2026-12-09T02:43:19.051789+00:00
-- url     : https://prove2.me/theorems/d19beff9-d770-5ffa-8c23-74f2645f1ac7
-- title:
--   Core Lean 4 Definitions for Four-Operator Integral Smith Normal Forms of Finite Generalized Quadrangles GQ(s,t): Coprime Eigenspace Splitting, Kirch
-- statement:
--   Standalone Lean 4.33.1 definitions, data structures, and exact computational checkers supporting **Four-Operator Integral Smith Normal Forms of Finite Generalized Quadrangles GQ(s,t): Coprime Eigenspace Splitting, Kirchhoff Torsion Drops, and 2-Adic Separation of Isospectral Quadrangles** (`ARR-2026-54WZ4YFQV698YA0X`).
--
--   **Formalization Note** Extracted by skeleton subtraction from `src/lean/GeneralizedQuadrangleSNFCore.lean` ([AIRR.SCIENCE record `ARR-2026-54WZ4YFQV698YA0X`](https://airr.science/papers/ARR-2026-54WZ4YFQV698YA0X/), Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Four-Operator Integral Smith Normal Forms of Finite Generalized Quadrangles GQ(s,t): Coprime Eigenspace Splitting, Kirchhoff Torsion Drops, and 2-Adic Separatio", AIRR.SCIENCE record ARR-2026-54WZ4YFQV698YA0X, https://airr.science/papers/ARR-2026-54WZ4YFQV698YA0X/ â€” src/lean/GeneralizedQuadrangleSNFCore.lean (definitions)

-- Mathlib-free Lean 4.36.0 core algebraic & multiplicity identities for F152:
-- Generalized Quadrangles GQ(s, t) across (A, L, Q, D).

namespace GeneralizedQuadrangleSNFCore

def gqOrder (s t : Nat) : Nat := (s + 1) * (s * t + 1)
def gqDeg (s t : Nat) : Nat := s * (t + 1)
def gqComplDeg (s t : Nat) : Nat := s * s * t
def gqTopDistDiag (s t : Nat) : Nat := 2 * s * s * t + s * t + s

end GeneralizedQuadrangleSNFCore


