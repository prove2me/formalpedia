-- Prove2me | Definitions.hex_31.hex_4e.Def_GrossWilsonK3_GromovHausdorff
-- name    : GrossWilsonK3_GromovHausdorff
-- status  : Definition
-- author  : @sideart314
-- created : 2026-11-29T04:59:20.268357+00:00
-- url     : https://prove2.me/theorems/314e2974-56e0-52c2-862e-348f417d4830
-- title:
--   Gromov–Hausdorff distance via approximation maps (Definition 6.1)
-- statement:
--   Let $(X,d_X)$ and $(Y,d_Y)$ be spaces with distance functions. Their **Gromov–Hausdorff distance is at most $\delta$** if there are maps $f:X\to Y$ and $g:Y\to X$, not necessarily continuous, such that for all $x,x_1,x_2\in X$ and $y,y_1,y_2\in Y$:
--   $$ |d_X(x_1,x_2)-d_Y(f x_1,f x_2)|<\delta,\qquad d_X(x,g(f(x)))<\delta, $$
--   $$ |d_Y(y_1,y_2)-d_X(g y_1,g y_2)|<\delta,\qquad d_Y(y,f(g(y)))<\delta. $$
--   The **Gromov–Hausdorff distance** $d_{GH}(X,Y)$ is the infimum of all such $\delta$. A sequence $(X,d_i)$ **converges** to $(Y,d_Y)$ if for every $\delta>0$ the distance is at most $\delta$ for all sufficiently large $i$.
--
--   This is the notion of convergence in Theorem 6.4. For compact metric spaces it is equivalent to the usual definition through $\delta$-dense subsets.
-- source:
--   M. Gross and P.M.H. Wilson, Large complex structure limits of K3 surfaces, J. Differential Geom. 55 (2000), 475-546, arXiv:math/0008018 (v3, April 2001), https://arxiv.org/abs/math/0008018; §6, Definition 6.1 (p. 59)

import Mathlib

/-!
# Gross–Wilson, Definition 6.1: Gromov–Hausdorff distance via approximation maps

Distances are given as plain functions `d : X → X → ℝ`, so that the definition applies directly to
the distance functions of Riemannian metrics.
-/

open Filter

noncomputable section

namespace GrossWilsonK3

/-- Definition 6.1: the Gromov–Hausdorff distance between `(X, dX)` and `(Y, dY)` is at most `δ`
(in the paper's strict-inequality form): there are maps `f : X → Y` and `g : Y → X`, not
necessarily continuous, with `|dX(x₁,x₂) - dY(f x₁, f x₂)| < δ`, `dX(x, g(f x)) < δ`, and the two
symmetric properties for `Y`. -/
def GHWithin {X Y : Type*} (dX : X → X → ℝ) (dY : Y → Y → ℝ) (δ : ℝ) : Prop :=
  ∃ (f : X → Y) (g : Y → X),
    (∀ x₁ x₂, |dX x₁ x₂ - dY (f x₁) (f x₂)| < δ) ∧ (∀ x, dX x (g (f x)) < δ) ∧
    (∀ y₁ y₂, |dY y₁ y₂ - dX (g y₁) (g y₂)| < δ) ∧ (∀ y, dY y (f (g y)) < δ)

/-- Definition 6.1: the Gromov–Hausdorff distance `d_GH(X, Y)`, the infimum of all `δ` for which
`GHWithin dX dY δ` holds. -/
def ghDist {X Y : Type*} (dX : X → X → ℝ) (dY : Y → Y → ℝ) : ℝ :=
  sInf {δ : ℝ | GHWithin dX dY δ}

/-- A sequence of metric spaces `(X, dᵢ)` converges in the Gromov–Hausdorff sense to `(Y, dY)`:
for every `δ > 0`, `d_GH((X, dᵢ), (Y, dY)) < δ` for all large `i` (equivalently `GHWithin dᵢ dY δ`
holds eventually). -/
def GHConverges {X Y : Type*} (d : ℕ → X → X → ℝ) (dY : Y → Y → ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ᶠ i in atTop, GHWithin (d i) dY δ

end GrossWilsonK3


