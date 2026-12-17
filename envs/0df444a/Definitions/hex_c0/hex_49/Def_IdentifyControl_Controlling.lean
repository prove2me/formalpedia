-- Prove2me | Definitions.hex_c0.hex_49.Def_IdentifyControl_Controlling
-- name    : IdentifyControl_Controlling
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T20:44:27.245033+00:00
-- url     : https://prove2.me/theorems/c049d864-287d-5a83-87dc-e0373762f460
-- title:
--   Controlling and identifying sets, non-degenerated pairs and the cost classes
-- statement:
--   Let $E$ be a finite ground set and $X\subseteq\mathbb R^E$. A cost function is a map $c:X\to\mathbb R$; a class of cost functions is a set $\mathcal C$ of them.
--
--   - **Controlling set** (Definition 2.1): $S\subseteq E$ is controlling for $(X,\mathcal C)$ if for every $c\in\mathcal C$ and every $x^*\in X$ there is $\gamma\in\mathbb R^S$ such that $\min_{x\in X}\{c(x)+\sum_{e\in S}\gamma_e x_e\}$ exists and is attained at $x^*$.
--   - **Identifying set**: $S$ is identifying for $X$ if for all $x\neq x'$ in $X$ there is $e\in S$ with $x_e\neq x'_e$. A **minimum-size** identifying set has least cardinality among identifying sets.
--   - $(X,\mathcal C)$ is **non-degenerated** if for all $x\neq x'$ in $X$ some $c\in\mathcal C$ has $c(x)\neq c(x')$.
--   - $X\subseteq\{0,1\}^E$: every coordinate of every point is $0$ or $1$.
--   - Cost classes: **convex** functions on the convex set $X$; functions with a **subgradient at every point** of $X$ (for every $x\in X$ some $g\in\mathbb R^E$ with $c(z)\ge c(x)+g^\top(z-x)$ for all $z\in X$); **linear** functions $c(x)=a^\top x$; **non-decreasing** functions ($x\le y$ componentwise implies $c(x)\le c(y)$).
--
--   **Formalization Note** A cost function is a function on $\mathbb R^E$ of which only the values on $X$ are used, and $\gamma$ is a vector on $E$ of which only the coordinates in $S$ enter the objective.
-- source:
--   Klimm and Matuschke, When to Identify Is to Control: On the Controllability of Combinatorial Optimization Problems, arXiv:2602.16311v1, Definition 2.1, p. 5 (PDF 6); §3, p. 6 (PDF 7); proof of Theorem 3.2, p. 7 (PDF 8); Theorem 5.3, p. 16 (PDF 17)

import Mathlib

set_option autoImplicit false

namespace IdentifyControl

open scoped BigOperators

/-- **Controlling set** (Klimm and Matuschke, arXiv:2602.16311v1, Definition 2.1, p. 5 (PDF 6)):
`S ⊆ E` is controlling for `(X, C)` if for every cost function `c ∈ C` and every `x* ∈ X` there is
`γ ∈ ℝ^S` such that the minimum `min_{x ∈ X} c(x) + ∑_{e ∈ S} γ_e x_e` exists and is attained at
`x*`.

**Formalization Note** The ground set `E` is a finite type and `X ⊆ ℝ^E` is a `Set (E → ℝ)`.
A cost function `c : X → ℝ` is represented by a function `(E → ℝ) → ℝ` of which only the values on
`X` are ever used (every function on `X` extends to `ℝ^E`, and every class below is defined through
the values on `X` only). The toll vector `γ ∈ ℝ^S` is a vector `γ : E → ℝ` of which only the
coordinates in `S` enter the objective. "The minimum exists and is attained at `x*`" is:
`x* ∈ X` and its objective value is at most that of every `x ∈ X`. -/
def IsControlling {E : Type} [Fintype E] (X : Set (E → ℝ)) (C : Set ((E → ℝ) → ℝ))
    (S : Finset E) : Prop :=
  ∀ c ∈ C, ∀ xstar ∈ X, ∃ γ : E → ℝ, ∀ x ∈ X,
    c xstar + ∑ e ∈ S, γ e * xstar e ≤ c x + ∑ e ∈ S, γ e * x e

/-- **Identifying set** (arXiv:2602.16311v1, §3, p. 6 (PDF 7)): `S ⊆ E` is identifying for
`X ⊆ ℝ^E` if `S ∩ {e ∈ E : x_e ≠ x'_e} ≠ ∅` for all `x, x' ∈ X` with `x ≠ x'`. -/
def IsIdentifying {E : Type} (X : Set (E → ℝ)) (S : Finset E) : Prop :=
  ∀ x ∈ X, ∀ x' ∈ X, x ≠ x' → ∃ e ∈ S, x e ≠ x' e

/-- **Non-degenerated pair** (arXiv:2602.16311v1, §3, p. 6 (PDF 7); written "non-degenerate" in
Corollary 3.6): `(X, C)` is non-degenerated if for all `x, x' ∈ X` with `x ≠ x'` there is `c ∈ C`
with `c(x) ≠ c(x')`. -/
def IsNonDegenerate {E : Type} (X : Set (E → ℝ)) (C : Set ((E → ℝ) → ℝ)) : Prop :=
  ∀ x ∈ X, ∀ x' ∈ X, x ≠ x' → ∃ c ∈ C, c x ≠ c x'

/-- A **minimum-size identifying set** for `X` (arXiv:2602.16311v1, §4, pp. 11–15 (PDF 12–16)):
an identifying set of least cardinality. -/
def IsMinIdentifying {E : Type} (X : Set (E → ℝ)) (S : Finset E) : Prop :=
  IsIdentifying X S ∧ ∀ S' : Finset E, IsIdentifying X S' → S.card ≤ S'.card

/-- `X ⊆ {0, 1}^E` (arXiv:2602.16311v1, Theorem 3.5, p. 8 (PDF 9)): every coordinate of every
point of `X` is `0` or `1`. -/
def IsBinary {E : Type} (X : Set (E → ℝ)) : Prop :=
  ∀ x ∈ X, ∀ e, x e = 0 ∨ x e = 1

/-- The class of **convex cost functions** on `X` (arXiv:2602.16311v1, Theorem 3.2, p. 7 (PDF 8)):
the functions `c : X → ℝ` that are convex on the convex set `X` (Mathlib's `ConvexOn ℝ X c`). -/
def convexCosts {E : Type} (X : Set (E → ℝ)) : Set ((E → ℝ) → ℝ) :=
  {c | ConvexOn ℝ X c}

/-- The class of cost functions with a **subgradient at every point of `X`**
(arXiv:2602.16311v1, proof of Theorem 3.2, p. 7 (PDF 8): "a vector `g ∈ ℝ^n` is a subgradient at
`x` if `c(z) ≥ c(x) + gᵀ(z − x)` for all `z ∈ X`"): the functions `c : X → ℝ` such that for every
`x ∈ X` some `g ∈ ℝ^E` satisfies `c(z) ≥ c(x) + gᵀ(z − x)` for all `z ∈ X`.

**Formalization Note** This is the class the proof of Theorem 3.2 actually uses ("When `c` is
convex, then for all `x ∈ X`, the subdifferential `∂c(x)` is non-empty"). Every such `c` is convex
on a convex `X`, and it contains every restriction to `X` of a finite convex function on `ℝ^E`;
a convex function on `X` may lack a subgradient at a relative-boundary point of `X`. -/
def subgradCosts {E : Type} [Fintype E] (X : Set (E → ℝ)) : Set ((E → ℝ) → ℝ) :=
  {c | ∀ x ∈ X, ∃ g : E → ℝ, ∀ z ∈ X, c x + ∑ e, g e * (z e - x e) ≤ c z}

/-- The class of **linear cost functions** `c(x) = aᵀx`, `a ∈ ℝ^E` (arXiv:2602.16311v1,
Example 3.8, p. 9 (PDF 10): "the set of all linear functions"). -/
def linearCosts {E : Type} [Fintype E] : Set ((E → ℝ) → ℝ) :=
  {c | ∃ a : E → ℝ, ∀ x, c x = ∑ e, a e * x e}

/-- The class of **non-decreasing cost functions** (arXiv:2602.16311v1, Theorem 5.3, p. 16
(PDF 17)): `x ≤ y` componentwise implies `c(x) ≤ c(y)`.

**Formalization Note** Monotone for the componentwise (product) order on `ℝ^E`. Restricted to a
finite set `X ⊆ {0,1}^E` of pairwise incomparable vectors (such as the incidence vectors of the
bases of a matroid) these are exactly the functions that are non-decreasing on `X`. -/
def monotoneCosts {E : Type} : Set ((E → ℝ) → ℝ) :=
  {c | Monotone c}

end IdentifyControl


