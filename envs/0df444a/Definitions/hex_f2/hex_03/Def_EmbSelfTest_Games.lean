-- Prove2me | Definitions.hex_f2.hex_03.Def_EmbSelfTest_Games
-- name    : EmbSelfTest_Games
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T06:36:45.249311+00:00
-- url     : https://prove2.me/theorems/f2039331-6b88-5290-85c2-61c15cb979ff
-- title:
--   Generalized nonlocal games, correlations, expected score, classical value (Definition 2.1)
-- statement:
--   Let $X,Y,A,B$ be finite sets. A **generalized nonlocal game** $G=(A,B,X,Y,\mu,V)$ consists of a probability distribution $\mu$ on $X\times Y$ ($\mu(x,y)\ge0$, $\sum_{x,y}\mu(x,y)=1$) and a real-valued **score** $V(a,b\mid x,y)$ (not necessarily $0/1$, possibly negative). A **correlation** is a family $p=\{p(a,b\mid x,y)\}\in\mathbb R^{A\times B\times X\times Y}$. The **expected score** of $p$ is
--   $$\omega(G,p)=\sum_{x,y}\sum_{a,b}\mu(x,y)\,V(a,b\mid x,y)\,p(a,b\mid x,y).$$
--   The **classical value** $\omega_c(G)$ is the largest expected score of a deterministic strategy $a=\alpha(x)$, $b=\beta(y)$, i.e. of the correlation $p(a,b\mid x,y)=[a=\alpha(x)][b=\beta(y)]$ (equivalently the maximum over the local polytope $C_c$, since $\omega$ is linear).
--
--   **Formalization Note** A correlation is `A → B → X → Y → ℝ` with argument order `p a b x y`. `classicalValue` is a supremum over the finite set of pairs of functions $(\alpha,\beta)$; it is only used for games with nonempty answer sets.
-- source:
--   Connor Paddock, Simon Schmidt, A commuting operator self-test for exact entanglement embezzlement, arXiv:2609.38083v2, Definition 2.1, pp. 6–7

import Mathlib

/-!
Generalized two-player nonlocal games, correlations, the expected score and the classical value
(Paddock–Schmidt, *A commuting operator self-test for exact entanglement embezzlement*,
arXiv:2609.38083v2, Section 2.2, Definition 2.1, pp. 6–7).

Conventions.
* The question sets `X`, `Y` and answer sets `A`, `B` are finite types (`Fintype`).
* A correlation is a family of reals `p a b x y = p(a, b | x, y)`, an element of
  `ℝ^{A × B × X × Y}` (with the product topology).
* The score `V a b x y = V(a, b | x, y)` is an arbitrary real number (a *generalized* game, as in
  [Col20]): it is not a `0/1` predicate and may be negative.
-/

namespace EmbSelfTest

/-- A (bipartite) correlation `{p(a, b | x, y)}` on questions `X × Y` and answers `A × B`
(arXiv:2609.38083v2, p. 6): `p a b x y = p(a, b | x, y)`. -/
abbrev Correlation (X Y A B : Type) := A → B → X → Y → ℝ

/-- A generalized two-player nonlocal game `G = (A, B, X, Y, µ, V)` (Definition 2.1, p. 6):
`µ` is a probability distribution on `X × Y` and `V : A × B × X × Y → ℝ` is a real-valued score
`V a b x y = V(a, b | x, y)`. -/
structure Game (X Y A B : Type) [Fintype X] [Fintype Y] where
  /-- the question distribution `µ(x, y)` -/
  μ : X → Y → ℝ
  /-- `µ(x, y) ≥ 0` -/
  μ_nonneg : ∀ x y, 0 ≤ μ x y
  /-- `Σ_{x,y} µ(x, y) = 1` -/
  μ_sum : ∑ x, ∑ y, μ x y = 1
  /-- the real-valued score `V(a, b | x, y)` -/
  V : A → B → X → Y → ℝ

variable {X Y A B : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]

/-- The expected score of a correlation `p` in the game `G` (p. 7):
`ω(G, p) = Σ_{x,y} Σ_{a,b} µ(x, y) V(a, b | x, y) p(a, b | x, y)`. -/
def score (G : Game X Y A B) (p : Correlation X Y A B) : ℝ :=
  ∑ x, ∑ y, ∑ a, ∑ b, G.μ x y * G.V a b x y * p a b x y

/-- The deterministic correlation of the classical strategy `a = α(x)`, `b = β(y)`:
`p(a, b | x, y) = 1` if `a = α(x)` and `b = β(y)`, and `0` otherwise. -/
def detCorr [DecidableEq A] [DecidableEq B] (α : X → A) (β : Y → B) : Correlation X Y A B :=
  fun a b x y => if α x = a ∧ β y = b then 1 else 0

/-- The classical value `ω_c(G)`: the largest expected score of a deterministic classical
strategy (equivalently, the supremum over the convex hull `C_c` of the deterministic
correlations, since the score is linear). The supremum is over a finite set. -/
noncomputable def classicalValue [DecidableEq A] [DecidableEq B] (G : Game X Y A B) : ℝ :=
  ⨆ (α : X → A), ⨆ (β : Y → B), score G (detCorr α β)

end EmbSelfTest


