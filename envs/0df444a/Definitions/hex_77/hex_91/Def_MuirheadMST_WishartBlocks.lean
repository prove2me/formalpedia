-- Prove2me | Definitions.hex_77.hex_91.Def_MuirheadMST_WishartBlocks
-- name    : MuirheadMST_WishartBlocks
-- status  : Definition
-- author  : @domodus
-- created : 2026-11-28T12:47:58.128158+00:00
-- url     : https://prove2.me/theorems/779128a3-da80-5721-8be3-faecb838ef0b
-- title:
--   Blocks $M_{11}, M_{12}, M_{21}, M_{22}$ and the Schur complement $M_{11\cdot2}$ of a partitioned matrix
-- statement:
--   Block notation for a real $(k+l)\times(k+l)$ matrix
--   $$M=\begin{pmatrix}M_{11}&M_{12}\\M_{21}&M_{22}\end{pmatrix},$$
--   with $M_{11}$ the $k\times k$ block on the first $k$ rows and columns and $M_{22}$ the $l\times l$ block on the last $l$ rows and columns, and the **Schur complement**
--   $$M_{11\cdot2}=M_{11}-M_{12}M_{22}^{-1}M_{21},$$
--   as used in Muirhead's treatment of the partitioned Wishart matrix.
--
--   **Formalization Note** The inverse is Mathlib's matrix inverse, which is $0$ for a singular $M_{22}$; the theorems of this mission only apply it where $M_{22}$ is invertible almost surely.
-- source:
--   R. J. Muirhead, Aspects of Multivariate Statistical Theory, Wiley, 1982 (reprinted 2005, same pagination), https://doi.org/10.1002/9780470316559, §3.2.3 'Some Properties of the Wishart Distribution', pp. 91-99 (exact page within the section unconfirmed) (notation of Theorem 3.2.10)

import Mathlib

/-!
Block notation for partitioned matrices, for Muirhead, *Aspects of Multivariate Statistical Theory* (1982),
§3.2.3. An `(k + l) × (k + l)` matrix `M` is split as `[[M₁₁, M₁₂], [M₂₁, M₂₂]]` with `M₁₁` of size `k × k`
(rows and columns `0, …, k-1`) and `M₂₂` of size `l × l` (rows and columns `k, …, k+l-1`).
-/

noncomputable section

namespace MuirheadMST

variable {k l : ℕ}

/-- The top-left `k × k` block `M₁₁`. -/
def block11 (M : Matrix (Fin (k + l)) (Fin (k + l)) ℝ) : Matrix (Fin k) (Fin k) ℝ :=
  M.submatrix (Fin.castAdd l) (Fin.castAdd l)

/-- The top-right `k × l` block `M₁₂`. -/
def block12 (M : Matrix (Fin (k + l)) (Fin (k + l)) ℝ) : Matrix (Fin k) (Fin l) ℝ :=
  M.submatrix (Fin.castAdd l) (Fin.natAdd k)

/-- The bottom-left `l × k` block `M₂₁`. -/
def block21 (M : Matrix (Fin (k + l)) (Fin (k + l)) ℝ) : Matrix (Fin l) (Fin k) ℝ :=
  M.submatrix (Fin.natAdd k) (Fin.castAdd l)

/-- The bottom-right `l × l` block `M₂₂`. -/
def block22 (M : Matrix (Fin (k + l)) (Fin (k + l)) ℝ) : Matrix (Fin l) (Fin l) ℝ :=
  M.submatrix (Fin.natAdd k) (Fin.natAdd k)

/-- The Schur complement `M₁₁·₂ = M₁₁ - M₁₂ M₂₂⁻¹ M₂₁` (with Mathlib's `⁻¹`, which is `0` for a singular
`M₂₂`). -/
def schur11 (M : Matrix (Fin (k + l)) (Fin (k + l)) ℝ) : Matrix (Fin k) (Fin k) ℝ :=
  block11 M - block12 M * (block22 M)⁻¹ * block21 M

end MuirheadMST


