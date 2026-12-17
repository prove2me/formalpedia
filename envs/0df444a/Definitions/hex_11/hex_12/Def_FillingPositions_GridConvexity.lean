-- Prove2me | Definitions.hex_11.hex_12.Def_FillingPositions_GridConvexity
-- name    : FillingPositions_GridConvexity
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T20:24:05.839487+00:00
-- url     : https://prove2.me/theorems/1112c11c-fe5e-5d02-975e-bb83fcb38d2b
-- title:
--   Convexity on a finite grid (convexity of $1/F$ on $\Theta$)
-- statement:
--   A function $\varphi:\Theta\to\mathbb R$ on a finite set $\Theta\subset\mathbb R$ is **convex on $\Theta$** if for all $\alpha\in(0,1)$ and all $\theta,\theta'\in\Theta$ with $\alpha\theta+(1-\alpha)\theta'\in\Theta$,
--   $$\varphi(\alpha\theta+(1-\alpha)\theta')\le\alpha\varphi(\theta)+(1-\alpha)\varphi(\theta').$$
--   It is **strictly convex on $\Theta$** if the inequality is strict whenever $\theta\neq\theta'$.
--
--   The finite set is given by an enumeration $x_0,\dots,x_{N-1}$ (injective in every use) and $\varphi$ by its values $\varphi_k=\varphi(x_k)$. The paper's condition is convexity of $1/F$ on the even grid $\Theta$; Section 5 uses convexity of $1/H(u^{-1}(\cdot;\gamma))$ on the finite set $u(Q;\gamma)$.
--
--   **Formalization Note** Strict convexity is not defined in the paper (Proposition 5, Corollary 2 use it): it is the strict inequality for distinct points. "Not convex" (Theorem 2) is the negation.
-- source:
--   Honarvar, Krysta and Tang, Filling Positions Without Transfers, arXiv:2602.10428v1, Section 3.1, p. 13; Section 5, pp. 23–24

import Mathlib

namespace FillingPositions

/-!
# Convexity on a finite grid

Honarvar, Krysta and Tang, *Filling Positions Without Transfers*, arXiv:2602.10428v1,
Section 3.1, p. 13 (convexity on `Θ`), and Section 5, pp. 23–24 (convexity on `u(Q; γ)`).

A function `φ : Θ → ℝ` on a finite set `Θ ⊂ ℝ` is *convex on `Θ`* if for all `α ∈ (0,1)` and all
`θ, θ' ∈ Θ` with `αθ + (1−α)θ' ∈ Θ`, `φ(αθ + (1−α)θ') ≤ αφ(θ) + (1−α)φ(θ')`.

**Formalization Note.**
* The finite set is given by an enumeration `x : Fin N → ℝ` (in every use `x` is injective: the
  even grid `k/(N−1)` for `N ≥ 2`, or `k ↦ u(q_k; γ)` with `u(·; γ)` strictly increasing), and the
  function on it by `φ : Fin N → ℝ`, so `φ k` is the value at the point `x k`. With `x` injective
  this is exactly the paper's three-point definition.
* *Strict* convexity is not defined in the paper (it is used in Proposition 5 and Corollary 2):
  it is the same inequality, strict, whenever `θ ≠ θ'`.
* "Not convex" (Theorem 2) is the negation of `ConvexOnGrid`.
-/

/-- Convexity of `φ` on the finite set `{x k}` (p. 13): for all `α ∈ (0,1)` and grid points
`x i`, `x j` whose combination `α x i + (1 − α) x j` is the grid point `x m`,
`φ m ≤ α φ i + (1 − α) φ j`. -/
def ConvexOnGrid {N : ℕ} (x : Fin N → ℝ) (φ : Fin N → ℝ) : Prop :=
  ∀ (i j m : Fin N) (α : ℝ), 0 < α → α < 1 → α * x i + (1 - α) * x j = x m →
    φ m ≤ α * φ i + (1 - α) * φ j

/-- Strict convexity of `φ` on the finite set `{x k}`: the inequality of `ConvexOnGrid` is strict
whenever the two points differ (`x i ≠ x j`). -/
def StrictConvexOnGrid {N : ℕ} (x : Fin N → ℝ) (φ : Fin N → ℝ) : Prop :=
  ∀ (i j m : Fin N) (α : ℝ), 0 < α → α < 1 → x i ≠ x j → α * x i + (1 - α) * x j = x m →
    φ m < α * φ i + (1 - α) * φ j

end FillingPositions


