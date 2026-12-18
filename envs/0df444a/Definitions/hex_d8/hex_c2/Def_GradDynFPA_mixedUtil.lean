-- Prove2me | Definitions.hex_d8.hex_c2.Def_GradDynFPA_mixedUtil
-- name    : GradDynFPA_mixedUtil
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T20:48:08.918137+00:00
-- url     : https://prove2.me/theorems/d8c21caf-aad7-5ab4-a954-0bb3c12aa8fa
-- title:
--   Finite normal-form games, the mixed extension, the utility gradient (3), time-average play and zero padding
-- statement:
--   A finite normal-form game (Definition 1, p. 6) is given by a finite set of players $\iota$, finite action sets $A_i$ and utilities $u_i : A = \times_i A_i \to \mathbb R$. A mixed strategy of player $i$ is a point of the simplex $\Delta(A_i) = \{x_i \in \mathbb R^{A_i} : x_i \ge 0,\ \mathbf 1^T x_i = 1\}$ (Mathlib's `stdSimplex`), and $X = \times_i \Delta(A_i)$ is the set of mixed-strategy profiles inside the ambient space $\times_i \mathbb R^{A_i}$ (`Profile A`). Defined here:
--
--   1. the **mixed extension** (Definition 2) $u_i(x) = \sum_{a \in A} \big(\prod_j x_j(a_j)\big) u_i(a)$;
--   2. the **utility gradient** (3) $\partial u_i(x)/\partial x_i(a_i) = \sum_{a_{-i}} \big(\prod_{j \ne i} x_j(a_j)\big) u_i(a_i, a_{-i})$, i.e. $\nabla_i u_i(x)$;
--   3. the Euclidean norm $\|v\|$ and inner product $\langle v, w\rangle$ on $\mathbb R^{\alpha}$ and the Euclidean norm of a profile;
--   4. the **time-average distribution of play** (p. 7) $\sigma(a) = \frac1T \sum_{t=1}^T \prod_j x^t_j(a_j)$;
--   5. the utilities of the **subgame** in which every player is restricted to $S_i \subseteq A_i$ (Algorithm 1, line 6), whose actions are the elements of $S_i$;
--   6. **zero padding** (Remark 1): a vector on $S_i$ is extended by $0$ to $A_i$, which identifies $\Delta(S_i)$ with a face of $\Delta(A_i)$.
-- source:
--   Mete Şeref Ahunbay, Weiqiang Zheng and Tao Lin, Gradient Dynamics in First-Price Auctions: Iterative Strategy Elimination via Cubic Potentials, arXiv:2606.05108v1, Definitions 1 and 2, p. 6 (PDF 6); equation (3), p. 8; time-average distribution, p. 7; Algorithm 1, p. 14; Remark 1, pp. 14–15

import Mathlib

/-!
# Finite normal-form games and their mixed extension

Ahunbay, Zheng and Lin, *Gradient Dynamics in First-Price Auctions: Iterative Strategy
Elimination via Cubic Potentials*, arXiv:2606.05108v1, Section 2: Definitions 1 and 2 (p. 6),
equation (3) (p. 8), the time-average distribution of play (p. 7), Remark 1 (pp. 14–15).

A finite normal-form game is given unbundled: a finite type `ι` of players (the paper's set
`N = {1, …, N}`), a finite type `A i` of actions of each player `i`, and utilities
`u : ι → (∀ i, A i) → ℝ` on the outcomes `A = ×ᵢ Aᵢ`. A mixed strategy of player `i` is a vector
`xᵢ ∈ ℝ^{Aᵢ}` in the standard simplex `Δ(Aᵢ)` (Mathlib's `stdSimplex ℝ (A i)`, which is exactly
`{xᵢ | xᵢ ≥ 0, 1ᵀxᵢ = 1}`), and a (mixed-strategy) profile is an element of the ambient space
`Profile A = ∀ i, A i → ℝ`; the set of mixed-strategy profiles is `X = ×ᵢ Δ(Aᵢ)`.
-/

namespace GradDynFPA

open Finset

noncomputable section

/-- The ambient Euclidean space `×ᵢ ℝ^{Aᵢ}` of (mixed-strategy) profiles. -/
abbrev Profile {ι : Type*} (A : ι → Type*) : Type _ := ∀ i, A i → ℝ

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*} [∀ i, Fintype (A i)]
  [∀ i, DecidableEq (A i)]

/-- The set `X = ×ᵢ Δ(Aᵢ)` of mixed-strategy profiles (Definition 2, p. 6). -/
def mixedProfiles (A : ι → Type*) [∀ i, Fintype (A i)] : Set (Profile A) :=
  {x | ∀ i, x i ∈ stdSimplex ℝ (A i)}

/-- The mixed extension of player `i`'s utility (Definition 2, p. 6), the multilinear polynomial
`uᵢ(x) = ∑_{a ∈ A} (∏_{j} xⱼ(aⱼ)) uᵢ(a)` on the ambient space. -/
def mixedUtil (u : ι → (∀ i, A i) → ℝ) (i : ι) (x : Profile A) : ℝ :=
  ∑ a : (∀ j, A j), (∏ j, x j (a j)) * u i a

/-- The utility gradient `∇ᵢuᵢ(x)` of player `i` over the coordinates of `Xᵢ` only, equation (3)
(p. 8): `∂uᵢ(x)/∂xᵢ(aᵢ) = ∑_{a₋ᵢ ∈ A₋ᵢ} (∏_{j ≠ i} xⱼ(aⱼ)) uᵢ(aᵢ, a₋ᵢ)`, written as the sum over
the outcomes `a` with `a i = aᵢ`. It is the ambient partial derivative of `mixedUtil u i` in the
coordinate `(i, aᵢ)`. -/
def utilGrad (u : ι → (∀ i, A i) → ℝ) (i : ι) (x : Profile A) : A i → ℝ :=
  fun ai => ∑ a ∈ univ.filter (fun a : (∀ j, A j) => a i = ai),
    (∏ j ∈ univ.erase i, x j (a j)) * u i a

/-- The Euclidean (`ℓ₂`) norm `‖v‖ = (∑ₐ v(a)²)^{1/2}` of a vector `v ∈ ℝ^α` (p. 7). -/
def l2 {α : Type*} [Fintype α] (v : α → ℝ) : ℝ :=
  Real.sqrt (∑ a, v a ^ 2)

/-- The Euclidean inner product `⟨v, w⟩ = ∑ₐ v(a) w(a)` on `ℝ^α`. -/
def dotp {α : Type*} [Fintype α] (v w : α → ℝ) : ℝ :=
  ∑ a, v a * w a

/-- The Euclidean norm of a profile, `‖x‖ = (∑ᵢ ∑_{aᵢ} xᵢ(aᵢ)²)^{1/2}`, the norm of `×ᵢ ℝ^{Aᵢ}`. -/
def pl2 (x : Profile A) : ℝ :=
  Real.sqrt (∑ i, ∑ a, x i a ^ 2)

/-- The time-average distribution of play over periods `t = 1, …, T` (p. 7):
`σ(a) = (1/T) ∑_{t=1}^{T} ∏ⱼ xⱼᵗ(aⱼ)`. -/
def timeAvg (x : ℕ → Profile A) (T : ℕ) (a : ∀ j, A j) : ℝ :=
  (1 / (T : ℝ)) * ∑ t ∈ Icc 1 T, ∏ j, x t j (a j)

/-- The utilities of the subgame `(N, (Sᵢ)ᵢ, (uᵢ)ᵢ)` in which every player `i` is restricted to the
actions `Sᵢ ⊆ Aᵢ` (Algorithm 1, line 6, p. 14): each `uᵢ` restricted to `×ᵢ Sᵢ`. The actions of the
subgame are the elements of the subtype `{a // a ∈ S i}`. -/
def subUtil (u : ι → (∀ i, A i) → ℝ) (S : ∀ i, Finset (A i)) :
    ι → (∀ i, {a // a ∈ S i}) → ℝ :=
  fun i b => u i (fun j => (b j).1)

/-- Zero padding of a subgame profile (Remark 1, pp. 14–15): the profile `φ(y) ∈ ×ᵢ ℝ^{Aᵢ}` with
`φ(y)ᵢ(aᵢ) = yᵢ(aᵢ)` for `aᵢ ∈ Sᵢ` and `0` otherwise; it maps `×ᵢ Δ(Sᵢ)` onto the product of
subsimplices `{x ∈ ×ᵢ Δ(Aᵢ) | xᵢ(aᵢ) = 0 ∀ aᵢ ∉ Sᵢ}`. -/
def pad (S : ∀ i, Finset (A i)) (y : Profile (fun i => {a // a ∈ S i})) : Profile A :=
  fun i a => if h : a ∈ S i then y i ⟨a, h⟩ else 0

/-- Zero padding of a single player's vector (Remark 1): `y ∈ ℝ^{S}` for `S ⊆ α` is sent to the
vector of `ℝ^α` equal to `y` on `S` and `0` off `S`. -/
def padS {α : Type*} [DecidableEq α] (S : Finset α) (y : {a // a ∈ S} → ℝ) : α → ℝ :=
  fun a => if h : a ∈ S then y ⟨a, h⟩ else 0

end

end GradDynFPA


