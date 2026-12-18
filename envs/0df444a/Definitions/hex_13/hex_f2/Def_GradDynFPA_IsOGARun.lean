-- Prove2me | Definitions.hex_13.hex_f2.Def_GradDynFPA_IsOGARun
-- name    : GradDynFPA_IsOGARun
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T20:52:14.951339+00:00
-- url     : https://prove2.me/theorems/13f29e79-526b-50fe-9059-fb32b9d5a6b5
-- title:
--   Euclidean projection onto the simplex and runs of online gradient ascent
-- statement:
--   **Online gradient ascent** (Section 2.2, p. 7): a player sets $x_i^{t+1} = \Pi_{\Delta(A_i)}[x_i^t + \eta_{it}\nabla_i u_i(x^t)]$, where $\Pi_C[x] = \arg\min_{x' \in C}\|x - x'\|$ is the Euclidean projection and the step sizes are non-increasing (and positive).
--
--   1. `IsSimplexProj y p`: $p$ is the Euclidean projection of $y$ onto $\Delta(\alpha)$ ($p \in \Delta(\alpha)$ and $\|y - p\| \le \|y - q\|$ for all $q \in \Delta(\alpha)$; the minimizer is unique).
--   2. `IsOGARun u blk η T x`: a $T$-period run for the partition $N = N_* \cup \bigcup_{\beta \in I} N_\beta$ of Propositions 2.2 and 3.1, encoded by `blk i = some β` ($i \in N_\beta$) or `none` ($i \in N_*$): every $x^t$ ($1 \le t \le T$) lies in $X$; each block's step sizes $\eta_{\beta t}$ are positive and non-increasing on $t = 1, \dots, T$; and every $i \in N_\beta$ updates $x_i^{t+1} = \Pi_{\Delta(A_i)}[x_i^t + \eta_{\beta t}\nabla_i u_i(x^t)]$ for $1 \le t \le T$. Players of $N_*$ and the first iterate are unconstrained (arbitrary, possibly adaptive, play).
--   3. `IsOGAPath η p T x`: a single learner on $\Delta(\alpha)$ against payoff vectors $p^t$ (Theorem 4.1): $x^1 \in \Delta(\alpha)$, positive non-increasing $\eta_t$ and $x^{t+1} = \Pi_{\Delta(\alpha)}[x^t + \eta_t p^t]$.
-- source:
--   Mete Şeref Ahunbay, Weiqiang Zheng and Tao Lin, Gradient Dynamics in First-Price Auctions: Iterative Strategy Elimination via Cubic Potentials, arXiv:2606.05108v1, Section 2.2, p. 7 (PDF 7); Propositions 2.2 and 3.1, pp. 10 and 13; Theorem 4.1, p. 18

import Mathlib
import Definitions.hex_d8.hex_c2.Def_GradDynFPA_mixedUtil

/-!
# Online gradient ascent

Ahunbay, Zheng and Lin, arXiv:2606.05108v1, Section 2.2 (p. 7), Propositions 2.2 and 3.1
(pp. 10, 13) and Theorem 4.1 (p. 18).

Player `i` running online gradient ascent sets `xᵢᵗ⁺¹ = Π_{Xᵢ}[xᵢᵗ + η_{it} ∇ᵢuᵢ(xᵗ)]`, with `Π` the
Euclidean projection onto the simplex and `(η_{it})_t` a non-increasing sequence of step sizes
(positive: `1/η_{iT}` appears in every bound). A run over the periods `t = 1, …, T` is recorded as
a sequence `x : ℕ → Profile A` (only `x 1, …, x (T + 1)` matter) subject to these constraints; the
first iterate is arbitrary, and players outside the learning blocks choose arbitrary mixed
strategies, possibly adaptively (the statements quantify over all such sequences).
-/

namespace GradDynFPA

open Finset

noncomputable section

/-- `p` is the Euclidean projection `Π_{Δ(α)}[y] = argmin_{q ∈ Δ(α)} ‖y − q‖` of `y` onto the
simplex (p. 7). The minimizer exists and is unique (`Δ(α)` is non-empty, closed and convex for
`α` non-empty), so this relation determines `p` from `y`. -/
def IsSimplexProj {α : Type*} [Fintype α] (y p : α → ℝ) : Prop :=
  p ∈ stdSimplex ℝ α ∧ ∀ q ∈ stdSimplex ℝ α, l2 (y - p) ≤ l2 (y - q)

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*} [∀ i, Fintype (A i)]
  [∀ i, DecidableEq (A i)]

/-- A `T`-period run of play (Propositions 2.2 and 3.1, pp. 10 and 13) for the partition
`N = N* ∪ ⋃_{β ∈ I} N_β` encoded by `blk : ι → Option I` (`blk i = some β` iff `i ∈ N_β`,
`blk i = none` iff `i ∈ N*`), with step sizes `η β t` shared by the players of block `N_β`:
* every `xᵗ`, `1 ≤ t ≤ T`, is a mixed-strategy profile (players of `N*` choose arbitrarily);
* every block's step sizes are positive and non-increasing on `t = 1, …, T`;
* every player `i ∈ N_β` runs online gradient ascent: for `1 ≤ t ≤ T`,
  `xᵢᵗ⁺¹ = Π_{Δ(Aᵢ)}[xᵢᵗ + η_{βt} ∇ᵢuᵢ(xᵗ)]`. -/
def IsOGARun (u : ι → (∀ i, A i) → ℝ) {I : Type*} (blk : ι → Option I) (η : I → ℕ → ℝ)
    (T : ℕ) (x : ℕ → Profile A) : Prop :=
  (∀ t ∈ Icc 1 T, x t ∈ mixedProfiles A) ∧
  (∀ β, ∀ t ∈ Icc 1 T, 0 < η β t) ∧
  (∀ β, ∀ s ∈ Icc 1 T, ∀ t ∈ Icc 1 T, s ≤ t → η β t ≤ η β s) ∧
  (∀ i β, blk i = some β → ∀ t ∈ Icc 1 T,
    IsSimplexProj (x t i + η β t • utilGrad u i (x t)) (x (t + 1) i))

/-- A single learner running online gradient ascent over `Δ(α)` for `T` periods against payoff
gradients `p¹, …, pᵀ` (Theorem 4.1, p. 18): `x¹ ∈ Δ(α)`, positive non-increasing step sizes on
`t = 1, …, T`, and `xᵗ⁺¹ = Π_{Δ(α)}[xᵗ + ηₜ pᵗ]` for `1 ≤ t ≤ T`. The payoff gradients are an
arbitrary sequence (they may depend on the past play). -/
def IsOGAPath {α : Type*} [Fintype α] (η : ℕ → ℝ) (p : ℕ → α → ℝ) (T : ℕ) (x : ℕ → α → ℝ) :
    Prop :=
  x 1 ∈ stdSimplex ℝ α ∧
  (∀ t ∈ Icc 1 T, 0 < η t) ∧
  (∀ s ∈ Icc 1 T, ∀ t ∈ Icc 1 T, s ≤ t → η t ≤ η s) ∧
  (∀ t ∈ Icc 1 T, IsSimplexProj (x t + η t • p t) (x (t + 1)))

end

end GradDynFPA


