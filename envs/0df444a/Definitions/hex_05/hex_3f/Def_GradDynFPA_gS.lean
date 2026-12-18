-- Prove2me | Definitions.hex_05.hex_3f.Def_GradDynFPA_gS
-- name    : GradDynFPA_gS
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T20:47:44.326783+00:00
-- url     : https://prove2.me/theorems/053f3d21-238f-5352-b32a-64c055487365
-- title:
--   The quadratic potentials h^S of (7) and the cubic potentials g^{S,c}
-- statement:
--   For a finite action set $\alpha$ and $S \subsetneq \alpha$, the quadratic potential (7)
--   $$h^S(x) = -\frac{1}{2|\alpha\setminus S|}\Big(1 - \sum_{a \in \alpha\setminus S} x(a)\Big)^2 - \frac12\sum_{a \in S} x(a)^2,$$
--   which generates the uniform deviation from the actions of $S$ to those of $\alpha \setminus S$, and the cubic potential of Section 4 (p. 17) $g^{S,c}(x) = h^S(x)(1 - c^T x)$ for a perturbation vector $c \in \mathbb R^\alpha$ (the paper takes $\mathbf 1^Tc = 0$ and $c = 0$ on $S$; each result states its conditions on $c$). Both are polynomials on $\mathbb R^\alpha$. Applied to a subset $A^\ell \subseteq \alpha$ of actions (as a type), they are the paper's $h^{S,\ell}$ (Observation 1) and $g^{S,c,\ell}$ (Proposition 4.3) on $\Delta(A^\ell)$. For $S = \alpha$ the factor $1/(2|\alpha\setminus S|)$ is $1/0 = 0$ in Lean; no result uses that case.
-- source:
--   Mete Şeref Ahunbay, Weiqiang Zheng and Tao Lin, Gradient Dynamics in First-Price Auctions: Iterative Strategy Elimination via Cubic Potentials, arXiv:2606.05108v1, equation (7), p. 11 (PDF 11); Section 4, p. 17; Observation 1, p. 15; Proposition 4.3, p. 19

import Mathlib

/-!
# The quadratic potentials `hˢ` of (7) and the cubic potentials `g^{S,c}`

Ahunbay, Zheng and Lin, arXiv:2606.05108v1, equation (7) (p. 11), Section 4 (p. 17),
Observation 1 (p. 15), Proposition 4.3 (p. 19).

For a finite action set `α` and `S ⊊ α`,
`hˢ(x) = −(1/(2|α \ S|)) (1 − ∑_{a ∈ α \ S} x(a))² − (1/2) ∑_{a ∈ S} x(a)²`, and for a perturbation
vector `c`, `g^{S,c}(x) = hˢ(x)(1 − cᵀx)`. Both are polynomials on the ambient space `ℝ^α`; the
paper uses them on `Δ(α)` with their ambient gradients. Applied to the subtype `{a // a ∈ Aˡ}`
they are the paper's `h^{S,ℓ}` and `g^{S,c,ℓ}` on `Δ(Aˡ)`.
-/

namespace GradDynFPA

open Finset

noncomputable section

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The quadratic potential (7):
`hˢ(x) = −(1/(2|α \ S|)) (1 − ∑_{a ∈ α \ S} x(a))² − (1/2) ∑_{a ∈ S} x(a)²`.
It is used only for proper subsets `S ⊊ α`, where `|α \ S| ≥ 1`. -/
def hS (S : Finset α) (x : α → ℝ) : ℝ :=
  -(1 / (2 * ((univ \ S).card : ℝ))) * (1 - ∑ a ∈ univ \ S, x a) ^ 2 -
    (1 / 2) * ∑ a ∈ S, x a ^ 2

/-- The cubic potential of Section 4 (p. 17): `g^{S,c}(x) = hˢ(x)(1 − cᵀx)`. The paper takes
`1ᵀc = 0` and `c(a) = 0` for `a ∈ S`; the results state which conditions they assume. -/
def gS (S : Finset α) (c : α → ℝ) (x : α → ℝ) : ℝ :=
  hS S x * (1 - ∑ a, c a * x a)

end

end GradDynFPA


