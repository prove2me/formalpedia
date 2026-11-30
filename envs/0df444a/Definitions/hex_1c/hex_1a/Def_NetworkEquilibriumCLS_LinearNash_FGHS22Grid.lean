-- Prove2me | Definitions.hex_1c.hex_1a.Def_NetworkEquilibriumCLS_LinearNash_FGHS22Grid
-- name    : NetworkEquilibriumCLS_LinearNash_FGHS22Grid
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T11:05:39.52514+00:00
-- url     : https://prove2.me/theorems/1c1acef0-e9d2-4093-946b-5dd02c35fa94
-- title:
--   Grid-wise bicubic interpolation on $[0,N]^2$ (FGHS22 §4.2)
-- statement:
--   Given corner data $D(i,j)=(f,f_x,f_y)$ at every integer point $(i,j)\in\mathbb Z^2$ and a grid size $N\ge1$, this defines the function $F:\mathbb R^2\to\mathbb R$ obtained by bicubic interpolation in every small square of the grid $\{0,\dots,N\}^2$. FGHS22 use this function in §4.2.
--
--   At a real point $(x,y)$, let $i$ be $\lfloor x\rfloor$ clamped to $\{0,\dots,N-1\}$, and $j$ likewise for $y$. Then
--
--   $$F(x,y)=f_{\square(i,j)}(x-i,\,y-j),$$
--
--   where $f_{\square(i,j)}$ is the bicubic interpolant of the small square with corners $(i,j),(i,j+1),(i+1,j),(i+1,j+1)$. Points outside $[0,N]^2$ use the polynomial of the nearest small square, as in the source. The definition also gives the two partial derivatives $F_x,F_y$ of the local polynomial.
-- source:
--   Fearnley, Goldberg, Hollender, Savani, The Complexity of Gradient Descent: CLS = PPAD ∩ PLS, J. ACM 70(1):7 (2022), arXiv:2011.01929, Section 4.2, p.40 (bicubic interpolation in every small square; extension to $\mathbb R^2$ by the nearest square)

import Mathlib
import Definitions.hex_d9.hex_2e.Def_NetworkEquilibriumCLS_LinearNash_FGHS22Bicubic

noncomputable section

namespace NetworkEquilibriumCLS.LinearNash.FGHS22

/-- The small square with bottom-left grid point `(i, j)`, read from corner data `D` on `ℤ²`. -/
def gridSq (D : ℤ → ℤ → Corner) (i j : ℤ) : Sq :=
  ⟨D i j, D i (j + 1), D (i + 1) j, D (i + 1) (j + 1)⟩

/-- Index of the small square used at the real coordinate `t` on the grid `{0, …, N}`:
`⌊t⌋` clamped to `{0, …, N - 1}` (points outside `[0, N]` use the nearest square). -/
def cellIdx (N : ℕ) (t : ℝ) : ℤ := max 0 (min ((N : ℤ) - 1) ⌊t⌋)

/-- The function obtained by bicubic interpolation in every small square of the grid
(FGHS22 §4.2): on the square with bottom-left corner `(i, j)` it is the bicubic interpolant in the
local coordinates `(x - i, y - j)`. -/
def gridF (D : ℤ → ℤ → Corner) (N : ℕ) (x y : ℝ) : ℝ :=
  (gridSq D (cellIdx N x) (cellIdx N y)).f (x - cellIdx N x) (y - cellIdx N y)

/-- Its partial derivative in `x` (FGHS22 Eq. (5) in local coordinates). -/
def gridFx (D : ℤ → ℤ → Corner) (N : ℕ) (x y : ℝ) : ℝ :=
  (gridSq D (cellIdx N x) (cellIdx N y)).fx (x - cellIdx N x) (y - cellIdx N y)

/-- Its partial derivative in `y`. -/
def gridFy (D : ℤ → ℤ → Corner) (N : ℕ) (x y : ℝ) : ℝ :=
  (gridSq D (cellIdx N x) (cellIdx N y)).fy (x - cellIdx N x) (y - cellIdx N y)

end NetworkEquilibriumCLS.LinearNash.FGHS22


