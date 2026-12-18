-- Prove2me | Definitions.hex_ef.hex_53.Def_GradDynFPA_EliminatesViaPotential
-- name    : GradDynFPA_EliminatesViaPotential
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T20:51:30.196502+00:00
-- url     : https://prove2.me/theorems/ef53a94f-4ec6-589b-983d-1deddb7c94ea
-- title:
--   Tangent cones, tangential and Lipschitz-differentiable potentials, rate of change, condition (11) and potential proofs (Definition 7)
-- statement:
--   1. The **tangent cone** (p. 8) $\mathcal{TC}_C[x] = \overline{\{\gamma(y - x) : y \in C, \gamma \ge 0\}}$.
--   2. For one player ($g : \mathbb R^\alpha \to \mathbb R$) and for profiles ($h : \times_i \mathbb R^{A_i} \to \mathbb R$): the ambient gradient (partial derivatives $\partial g(y)/\partial y(a)$, resp. $\partial h(x)/\partial x_i(a_i)$, from the Fréchet derivative); $g$ (resp. $h$) is **tangential** (Definition 6) if it is differentiable at every point of $\Delta(\alpha)$ (resp. $X$) and its gradient lies in the tangent cone there; it is **Lipschitz-differentiable** with modulus $L$ if moreover $\|\nabla g(y) - \nabla g(z)\| \le L\|y - z\|$ on the simplex (resp. $X$), Euclidean norms.
--   3. The **rate of change** (p. 10) $\sum_i \langle \nabla_i h(x), \nabla_i u_i(x)\rangle$.
--   4. The **Lyapunov condition (11)** (p. 13) for action sets $A'_i \subseteq A_i$: $\sum_i \langle \nabla_i h(x), \nabla_i u_i(x)\rangle \ge \sum_{a \in A}\big(\prod_j x_j(a_j)\big)\,\mathbb I[\exists i, a_i \in A'_i]$ for all $x \in X$.
--   5. **Definition 7**: with $A'_i \subsetneq A_i$ for every $i$ and some $A'_i$ non-empty, $(A'_i)_i$ are **eliminated via a potential proof by $h$** if $h$ is Lipschitz-differentiable, tangential and satisfies (11).
-- source:
--   Mete Şeref Ahunbay, Weiqiang Zheng and Tao Lin, Gradient Dynamics in First-Price Auctions: Iterative Strategy Elimination via Cubic Potentials, arXiv:2606.05108v1, tangent cone and Definition 6, p. 8 (PDF 8); rate of change, p. 10; condition (11) and Definition 7, p. 13

import Mathlib
import Definitions.hex_d8.hex_c2.Def_GradDynFPA_mixedUtil

/-!
# Tangential and Lipschitz-differentiable potentials, the rate of change, and potential proofs

Ahunbay, Zheng and Lin, arXiv:2606.05108v1: the tangent cone and Definition 6 (p. 8), the
(position dependent) rate of change (p. 10), the Lyapunov condition (11) and Definition 7 (p. 13).

Potentials are real functions on the ambient space (`ℝ^α` for one player, `×ᵢ ℝ^{Aᵢ}` for a
profile), and their gradient is the ambient gradient, computed from the Fréchet derivative:
`∂h(x)/∂xᵢ(aᵢ) = Dh(x)[e_{i,aᵢ}]`. Every property is required at the points of the simplex
(product of simplices) only, where the function is required to be differentiable.
-/

namespace GradDynFPA

open Finset

noncomputable section

/-- The tangent cone `TC_C[x]` to a convex set `C` at `x` (p. 8): the closure of the pointed cone
`{γ(y − x) | y ∈ C, γ ≥ 0}`. -/
def tangentCone {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] (C : Set E)
    (x : E) : Set E :=
  closure {z | ∃ y ∈ C, ∃ γ : ℝ, 0 ≤ γ ∧ z = γ • (y - x)}

/-! ### One player: functions on `ℝ^α`, the simplex `Δ(α)` -/

section Single

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The ambient gradient `∇g(y) ∈ ℝ^α` of `g : ℝ^α → ℝ` at `y`: its `a`-th entry is the partial
derivative `∂g(y)/∂y(a)`. -/
def vgrad (g : (α → ℝ) → ℝ) (y : α → ℝ) : α → ℝ :=
  fun a => fderiv ℝ g y (Pi.single a 1)

/-- `g` is **tangential** over `Δ(α)` (Definition 6, p. 8): it is differentiable at every
`y ∈ Δ(α)` and `∇g(y) ∈ TC_{Δ(α)}[y]`. -/
def IsTangentialS (g : (α → ℝ) → ℝ) : Prop :=
  ∀ y ∈ stdSimplex ℝ α, DifferentiableAt ℝ g y ∧ vgrad g y ∈ tangentCone (stdSimplex ℝ α) y

/-- `g` is Lipschitz-differentiable over `Δ(α)` with Lipschitz modulus `L` (Definition 6, p. 8):
differentiable at every point of `Δ(α)`, and `‖∇g(y) − ∇g(z)‖ ≤ L ‖y − z‖` for all
`y, z ∈ Δ(α)` (Euclidean norms). -/
def IsLipDiffS (g : (α → ℝ) → ℝ) (L : ℝ) : Prop :=
  (∀ y ∈ stdSimplex ℝ α, DifferentiableAt ℝ g y) ∧
    ∀ y ∈ stdSimplex ℝ α, ∀ z ∈ stdSimplex ℝ α, l2 (vgrad g y - vgrad g z) ≤ L * l2 (y - z)

/-- `g` is **Lipschitz-differentiable** over `Δ(α)` (Definition 6): `∇g` admits a Lipschitz
modulus on `Δ(α)`. -/
def LipschitzDifferentiableS (g : (α → ℝ) → ℝ) : Prop :=
  ∃ L : ℝ, IsLipDiffS g L

end Single

/-! ### Profiles: functions on `×ᵢ ℝ^{Aᵢ}`, the product of simplices `X` -/

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*} [∀ i, Fintype (A i)]
  [∀ i, DecidableEq (A i)]

/-- The ambient gradient of `h : ×ᵢ ℝ^{Aᵢ} → ℝ` at `x`: its `(i, aᵢ)` entry is
`∂h(x)/∂xᵢ(aᵢ)`; `pgrad h x i = ∇ᵢh(x)` is the gradient over the coordinates of `Xᵢ` only. -/
def pgrad (h : Profile A → ℝ) (x : Profile A) : Profile A :=
  fun i a => fderiv ℝ h x (Pi.single i (Pi.single a (1 : ℝ)))

/-- `h` is **tangential** over `X = ×ᵢ Δ(Aᵢ)` (Definition 6, p. 8): it is differentiable at every
`x ∈ X` and `∇h(x) ∈ TC_X[x]`. -/
def IsTangentialP (h : Profile A → ℝ) : Prop :=
  ∀ x ∈ mixedProfiles A, DifferentiableAt ℝ h x ∧ pgrad h x ∈ tangentCone (mixedProfiles A) x

/-- `h` is Lipschitz-differentiable over `X` with Lipschitz modulus `L` (Definition 6):
differentiable at every point of `X`, and `‖∇h(x) − ∇h(y)‖ ≤ L ‖x − y‖` for `x, y ∈ X`
(Euclidean norms on `×ᵢ ℝ^{Aᵢ}`). -/
def IsLipDiffP (h : Profile A → ℝ) (L : ℝ) : Prop :=
  (∀ x ∈ mixedProfiles A, DifferentiableAt ℝ h x) ∧
    ∀ x ∈ mixedProfiles A, ∀ y ∈ mixedProfiles A, pl2 (pgrad h x - pgrad h y) ≤ L * pl2 (x - y)

/-- `h` is **Lipschitz-differentiable** over `X` (Definition 6): `∇h` admits a Lipschitz modulus
on `X`. -/
def LipschitzDifferentiableP (h : Profile A → ℝ) : Prop :=
  ∃ L : ℝ, IsLipDiffP h L

/-- The (position dependent) **rate of change** of `h` (p. 10):
`∑ᵢ ⟨∇ᵢh(x), ∇ᵢuᵢ(x)⟩`, with the utility gradients (3). -/
def rate (u : ι → (∀ i, A i) → ℝ) (h : Profile A → ℝ) (x : Profile A) : ℝ :=
  ∑ i, ∑ a, pgrad h x i a * utilGrad u i x a

/-- The probability, under the product distribution `x`, that some player `i` plays an action in
`A'ᵢ`: `∑_{a ∈ A} (∏ⱼ xⱼ(aⱼ)) 𝕀[∃ i, aᵢ ∈ A'ᵢ]`, the right-hand side of (11). -/
def elimMass (A' : ∀ i, Finset (A i)) (x : Profile A) : ℝ :=
  ∑ a : (∀ j, A j), (∏ j, x j (a j)) * (if ∃ i, a i ∈ A' i then 1 else 0)

/-- The **Lyapunov condition (11)** (p. 13) for `h` and the action sets `(A'ᵢ)ᵢ`:
`∑ᵢ ⟨∇ᵢh(x), ∇ᵢuᵢ(x)⟩ ≥ ∑_{a ∈ A} (∏ⱼ xⱼ(aⱼ)) 𝕀[∃ i, aᵢ ∈ A'ᵢ]` for every `x ∈ X`. -/
def LyapunovCond (u : ι → (∀ i, A i) → ℝ) (h : Profile A → ℝ) (A' : ∀ i, Finset (A i)) :
    Prop :=
  ∀ x ∈ mixedProfiles A, elimMass A' x ≤ rate u h x

/-- **Definition 7** (p. 13): with `A'ᵢ ⊊ Aᵢ` for every player and at least one `A'ᵢ` non-empty,
`(A'ᵢ)ᵢ` are **eliminated via a potential proof by `h`** if `h : ×ᵢ Δ(Aᵢ) → ℝ` is
Lipschitz-differentiable, tangential, and satisfies (11) for `(A'ᵢ)ᵢ`. -/
def EliminatesViaPotential (u : ι → (∀ i, A i) → ℝ) (A' : ∀ i, Finset (A i))
    (h : Profile A → ℝ) : Prop :=
  (∀ i, A' i ⊂ univ) ∧ (∃ i, (A' i).Nonempty) ∧ LipschitzDifferentiableP h ∧ IsTangentialP h ∧
    LyapunovCond u h A'

end

end GradDynFPA


