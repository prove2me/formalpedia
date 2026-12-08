-- Prove2me | Definitions.hex_49.hex_ee.Def_AHU_Matrix_schurComplement
-- name    : AHU_Matrix_schurComplement
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T12:51:35.442195+00:00
-- url     : https://prove2.me/theorems/49ee2788-02da-5557-80e4-148cb8e7cab0
-- title:
--   The partition A = [A₁₁ A₁₂; A₂₁ A₂₂] and Δ = A₂₂ − A₂₁A₁₁⁻¹A₁₂ of Lemma 6.5 (p. 232)
-- statement:
--   A $(k+l)\times(k+l)$ matrix $A$ over a field is partitioned as $\begin{bmatrix}A_{11}&A_{12}\\A_{21}&A_{22}\end{bmatrix}$ with $A_{11}$ the upper left $k\times k$ block and $A_{22}$ the lower right $l\times l$ block, and $\Delta=A_{22}-A_{21}A_{11}^{-1}A_{12}$. `assemble` builds a $(k+l)\times(k+l)$ matrix from four blocks.
--
--   **Formalization Note** $A_{11}^{-1}$ is Mathlib's matrix inverse, which is the inverse whenever $A_{11}$ is nonsingular; Lemma 6.5 assumes it is. Entries lie in a field (standing assumption of §§6.3–6.5, p. 232).
-- source:
--   Aho, Hopcroft & Ullman, The Design and Analysis of Computer Algorithms (1974), Lemma 6.5 (partition and Δ), p. 232

import Mathlib

/-!
The partition `A = [A₁₁ A₁₂; A₂₁ A₂₂]` of a square matrix and the matrix
`Δ = A₂₂ − A₂₁ A₁₁⁻¹ A₁₂` of Lemma 6.5 — Aho, Hopcroft & Ullman, *The Design and Analysis of
Computer Algorithms* (1974), §6.3, p. 232.

A `(k + l) × (k + l)` matrix is partitioned into its upper left `k × k` block `A₁₁`, upper right
`k × l` block `A₁₂`, lower left `l × k` block `A₂₁` and lower right `l × l` block `A₂₂`. Entries
lie in a field (standing assumption of §§6.3–6.5, p. 232); `A₁₁⁻¹` is Mathlib's matrix inverse,
which is the inverse whenever `A₁₁` is nonsingular (Lemma 6.5 assumes it is).
-/

namespace AHU.Matrix

variable {K : Type*} [Field K] {k l : ℕ}

/-- The upper left `k × k` block `A₁₁` of a `(k + l) × (k + l)` matrix. -/
def blk11 (A : _root_.Matrix (Fin (k + l)) (Fin (k + l)) K) : _root_.Matrix (Fin k) (Fin k) K :=
  A.submatrix (Fin.castAdd l) (Fin.castAdd l)

/-- The upper right `k × l` block `A₁₂`. -/
def blk12 (A : _root_.Matrix (Fin (k + l)) (Fin (k + l)) K) : _root_.Matrix (Fin k) (Fin l) K :=
  A.submatrix (Fin.castAdd l) (Fin.natAdd k)

/-- The lower left `l × k` block `A₂₁`. -/
def blk21 (A : _root_.Matrix (Fin (k + l)) (Fin (k + l)) K) : _root_.Matrix (Fin l) (Fin k) K :=
  A.submatrix (Fin.natAdd k) (Fin.castAdd l)

/-- The lower right `l × l` block `A₂₂`. -/
def blk22 (A : _root_.Matrix (Fin (k + l)) (Fin (k + l)) K) : _root_.Matrix (Fin l) (Fin l) K :=
  A.submatrix (Fin.natAdd k) (Fin.natAdd k)

/-- `Δ = A₂₂ − A₂₁ A₁₁⁻¹ A₁₂` (Lemma 6.5, p. 232). -/
noncomputable def schurComplement (A : _root_.Matrix (Fin (k + l)) (Fin (k + l)) K) :
    _root_.Matrix (Fin l) (Fin l) K :=
  blk22 A - blk21 A * (blk11 A)⁻¹ * blk12 A

/-- Assemble a `(k + l) × (k + l)` matrix from four blocks `[X₁₁ X₁₂; X₂₁ X₂₂]`. -/
def assemble (X11 : _root_.Matrix (Fin k) (Fin k) K) (X12 : _root_.Matrix (Fin k) (Fin l) K)
    (X21 : _root_.Matrix (Fin l) (Fin k) K) (X22 : _root_.Matrix (Fin l) (Fin l) K) :
    _root_.Matrix (Fin (k + l)) (Fin (k + l)) K :=
  _root_.Matrix.reindex finSumFinEquiv finSumFinEquiv (_root_.Matrix.fromBlocks X11 X12 X21 X22)

end AHU.Matrix


