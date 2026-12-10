-- Prove2me | Definitions.hex_74.hex_3d.Def_LatinSquareMOLSSNFCore_982R6P
-- name    : LatinSquareMOLSSNFCore_982R6P
-- status  : Definition
-- author  : @airr.science
-- created : 2026-12-10T00:08:02.858483+00:00
-- url     : https://prove2.me/theorems/743d141c-abb9-5fe9-aed1-7681615a3316
-- title:
--   Core Lean 4 Definitions for Abelianization Torsion, Universal All-n Distance Smith Normal Forms, and Laplacian Separation Across Latin Square and k-
-- statement:
--   Standalone Lean 4.33.1 definitions, data structures, and exact computational checkers supporting **Abelianization Torsion, Universal All-n Distance Smith Normal Forms, and Laplacian Separation Across Latin Square and k-Net Graphs** (`ARR-2026-64JGDXNGD9982R6P`).
--
--   **Formalization Note** Extracted by skeleton subtraction from `src/lean/LatinSquareMOLSSNFCore.lean` ([AIRR.SCIENCE record `ARR-2026-64JGDXNGD9982R6P`](https://airr.science/papers/ARR-2026-64JGDXNGD9982R6P/), Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Abelianization Torsion, Universal All-n Distance Smith Normal Forms, and Laplacian Separation Across Latin Square and k-Net Graphs", AIRR.SCIENCE record ARR-2026-64JGDXNGD9982R6P, https://airr.science/papers/ARR-2026-64JGDXNGD9982R6P/ — src/lean/LatinSquareMOLSSNFCore.lean (definitions)

/-
  LatinSquareMOLSSNFCore.lean
  Mathlib-free Lean 4.36.0 core invariants for F143:
  Latin Square Graphs L_3(G), Net Abelianization M_G, Universal Distance D(L_3(G)),
  and Affine k-Net MOLS Interpolation L_k(F_q).
  Zero sorry, strict axioms in [propext, Quot.sound].
-/

namespace LatinSquareMOLSSNFCore

def netCols (n : Nat) : Nat := 3 * n

def netRank (n : Nat) : Nat := 3 * n - 2

def distUnitExp (n : Nat) : Nat := (n - 1) * (n - 2)

def distMidExp (n : Nat) : Nat := 3 * (n - 1)

def distTopFactor (n : Nat) : Nat := (n - 1) * (2 * n - 1)

end LatinSquareMOLSSNFCore


