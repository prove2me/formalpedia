-- Prove2me | Definitions.hex_9b.hex_e8.Def_Sawin2026_Slopes
-- name    : Sawin2026_Slopes
-- status  : Definition
-- author  : @Meshaal Alenezi
-- created : 2026-12-05T16:35:52.48551+00:00
-- url     : https://prove2.me/theorems/9be8d090-78d8-5e04-9472-05f9df0f15a5
-- title:
--   Gram determinants and slopes of lattices spanned by real row vectors
-- statement:
--   For a real matrix $M\in\mathbb R^{m\times d}$ (rows indexed by a finite type), the Gram determinant is
--   $$G(M)=\det(MM^{\mathsf T}),$$
--   the squared covolume of the lattice spanned by the rows when they are linearly independent. The slope of that lattice is
--   $$\mu(M)=-\frac{\log G(M)}{2m},$$
--   that is degree over rank with $\deg=-\log\operatorname{covol}=-\tfrac12\log G$. The slope is meaningful only for independent rows; for dependent rows $G=0$ and Lean's convention $\log 0=0$ gives $\mu=0$.
--
--   These definitions support the slope reading of Sawin's reformulation of Theorem C (minimal covolumes of sublattices define slopes).
-- source:
--   W. Sawin, replies to K. Pratt's note 'GRH from A, B, C' (Dec 2026, GRH Polymath Zulip, channel 'overall structure'): minimal covolumes of sublattices define slopes of lattices. Normalization: slope = degree / rank, degree = -log covolume.

import Mathlib

/-!
# Gram determinants and slopes of lattices spanned by real row vectors

Sources: W. Sawin, replies to K. Pratt's note "GRH from A, B, C" (December 2026): minimal
covolumes of sublattices define slopes of lattices. Convention used: slope `μ = deg / rank`
with `deg = - log covol`, the usual normalization in Arakelov geometry of Euclidean lattices.
-/

open Matrix

namespace Sawin2026.Slopes

/-- Gram determinant `det (M Mᵀ)` of the rows of a real matrix: the squared covolume of the
lattice they span when they are independent. -/
noncomputable def gramR {m : Type*} [Fintype m] [DecidableEq m] {d : ℕ}
    (M : Matrix m (Fin d) ℝ) : ℝ :=
  (M * Mᵀ).det

/-- The slope `-log G / (2 · rank)` of the lattice spanned by the rows of `M`, with the standard
inner product (`deg = - log covol = -(1/2) log G`). Meaningful for independent rows; for
dependent rows `log 0 = 0` makes it `0`. -/
noncomputable def latticeSlope {m : Type*} [Fintype m] [DecidableEq m] {d : ℕ}
    (M : Matrix m (Fin d) ℝ) : ℝ :=
  -Real.log (gramR M) / (2 * Fintype.card m)

end Sawin2026.Slopes


