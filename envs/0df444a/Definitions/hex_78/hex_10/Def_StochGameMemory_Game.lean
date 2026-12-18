-- Prove2me | Definitions.hex_78.hex_10.Def_StochGameMemory_Game
-- name    : StochGameMemory_Game
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:44:22.081492+00:00
-- url     : https://prove2.me/theorems/7810e0eb-fb12-5241-b3aa-9b9e5f816dfd
-- title:
--   Stochastic game, absorbing state, discounted value v_λ (Shapley fixed point), v = lim v_λ, discounted-optimal stationary strategies (§2.1, §4)
-- statement:
--   **Stochastic game** (§2.1, p. 5, PDF 6). A two-player zero-sum stochastic game $\Gamma=(Z,I,J,r,p)$ has a state space $Z$, action sets $I$, $J$ of Players 1 and 2 (finite and nonempty in every result), a payoff $r:Z\times I\times J\to\mathbb R$ to Player 1 (the maximizer) and a transition function $p:Z\times I\times J\to\Delta(Z)$. A state $z$ is **absorbing** if $p(z,i,j)=\delta_z$ for all $i,j$ (p. 6, PDF 7).
--
--   **Discounted value** (§4, pp. 9-10, PDF 10-11). The $\lambda$-discounted game has total payoff $\sum_{i\ge1}\lambda(1-\lambda)^{i-1}x_i$, so $\lambda\in(0,1]$ is the discount rate. Its local game at $z$ with continuation $w\in\mathbb R^Z$ is the $I\times J$ matrix with entries $\lambda r(z,i,j)+(1-\lambda)\sum_{z'}p(z'\mid z,i,j)w(z')$. $v_\lambda$ is the fixed point of the Shapley operator: $w(z)$ is the value of the local game at $z$ for every $z$ (value in the sense of the published `ShapleySnowSG.Kernel.IsMatVal`). The **value of the stochastic game** is $v(z)=\lim_{\lambda\to0+}v_\lambda(z)$ (p. 13, PDF 14).
--
--   A stationary strategy $x:Z\to\Delta(I)$ is **optimal in the $\lambda$-discounted game** if $\sum_i x(z)[i]\,(\lambda r(z,i,j)+(1-\lambda)\sum_{z'}p(z'\mid z,i,j)v_\lambda(z'))\ge v_\lambda(z)$ for every $z$ and $j$ (the property used as (20), PDF 16).
--
--   **Formalization Note.** For $0<\lambda\le1$ the Shapley fixed point exists and is unique (Shapley [29]; the published `ShapleySnowSG.Kernel.shapley_fixed_point`), so `discValue Γ λ` is the discounted value; outside $(0,1]$ it is a junk value that no result evaluates. $v$ is `limUnder (𝓝[>] 0)`, the limit, which exists by Bewley–Kohlberg [4].
-- source:
--   Hansen, Ibsen-Jensen and Neyman, Stochastic Games with Limited Public Memory, arXiv:2505.02623v1, §2.1, pp. 5-6 (PDF 6-7); §4, pp. 9-10, 13 (PDF 10-11, 14)

import Mathlib
import Definitions.hex_c4.hex_9c.Def_ShapleySnowSG_Kernel_MatrixGame

open Filter Topology

namespace StochGameMemory

/-- A two-player zero-sum stochastic game `Γ = (Z, I, J, r, p)` (Hansen, Ibsen-Jensen and Neyman,
*Stochastic Games with Limited Public Memory*, arXiv:2505.02623v1, §2.1, p. 5 (PDF 6)): the state
space `Z` and the action sets `I`, `J` of Players 1 and 2 are the type parameters (finite and
nonempty wherever a result is stated), `r : Z × I × J → ℝ` is the stage payoff to Player 1 (the
maximizer) and `p : Z × I × J → Δ(Z)` the transition function. Theorem 1 writes the transition as
`q`; it is the same `p`. -/
structure StochasticGame (Z I J : Type*) where
  /-- the stage payoff `r(z, i, j)` to Player 1 -/
  r : Z → I → J → ℝ
  /-- the transition law `p(· | z, i, j) ∈ Δ(Z)` -/
  p : Z → I → J → PMF Z

namespace StochasticGame

variable {Z I J : Type*}

/-- A state `z` is absorbing when `p(z, i, j) = δ_z` for all action pairs (§2.1, p. 6, PDF 7). -/
def IsAbsorbing (Γ : StochasticGame Z I J) (z : Z) : Prop :=
  ∀ i j, Γ.p z i j = PMF.pure z

variable [Fintype Z] [Fintype I] [Fintype J]

/-- The one-shot (Shapley) matrix game at state `z` of the `λ`-discounted game with continuation
vector `w`: entries `λ r(z,i,j) + (1 − λ) Σ_{z'} p(z' | z,i,j) w(z')`. The `λ`-discounted game has
total payoff `Σ_{i ≥ 1} λ (1 − λ)^{i−1} x_i` (§4, p. 9, PDF 10), so `λ` is the discount *rate*. -/
noncomputable def localGame (Γ : StochasticGame Z I J) (lam : ℝ) (w : Z → ℝ) (z : Z) :
    Matrix I J ℝ :=
  Matrix.of fun i j => lam * Γ.r z i j + (1 - lam) * ∑ z', (Γ.p z i j z').toReal * w z'

/-- `w` is a fixed point of the Shapley operator of the `λ`-discounted game: at every state `z`,
`w(z)` is the value (`ShapleySnowSG.Kernel.IsMatVal`, a published definition) of the local game
`localGame Γ λ w z`. -/
def IsShapleyFixed (Γ : StochasticGame Z I J) (lam : ℝ) (w : Z → ℝ) : Prop :=
  ∀ z, ShapleySnowSG.Kernel.IsMatVal (Γ.localGame lam w z) (w z)

/-- `v_λ`, the value of the `λ`-discounted game as a function of the initial state (§4, p. 10,
PDF 11, citing Shapley [29]): the fixed point of the Shapley operator.

**Formalization Note.** For `0 < λ ≤ 1` the fixed point exists and is unique (Shapley; the
published `ShapleySnowSG.Kernel.shapley_fixed_point`), so `discValue Γ λ` is that fixed point.
Outside `(0, 1]` the value is a chosen fixed point if one exists and `0` otherwise; no result of
the mission evaluates `v_λ` outside `(0, 1)`. -/
noncomputable def discValue (Γ : StochasticGame Z I J) (lam : ℝ) : Z → ℝ := by
  classical
  exact if h : ∃ w, Γ.IsShapleyFixed lam w then h.choose else 0

/-- `v(z) = lim_{λ → 0+} v_λ(z)`, the value of the stochastic game (§4, p. 13, PDF 14; p. 2,
PDF 3). The limit exists by Bewley and Kohlberg [4] (cited, not proved here).

**Formalization Note.** `limUnder` of the right-sided neighbourhood filter of `0`; its value is
the limit whenever the limit exists, which Bewley–Kohlberg guarantees for every finite game. -/
noncomputable def limValue (Γ : StochasticGame Z I J) (z : Z) : ℝ :=
  limUnder (𝓝[>] (0 : ℝ)) (fun lam => Γ.discValue lam z)

/-- A stationary strategy `x : Z → Δ(I)` of Player 1 is optimal in the `λ`-discounted game: at
every state `z` and against every action `j` of Player 2,
`Σ_i x(z)[i] (λ r(z,i,j) + (1 − λ) Σ_{z'} p(z' | z,i,j) v_λ(z')) ≥ v_λ(z)`
(the property used as (20), p. 15, PDF 16). -/
def IsDiscOptimalStationary (Γ : StochasticGame Z I J) (lam : ℝ) (x : Z → PMF I) : Prop :=
  ∀ z j, Γ.discValue lam z ≤ ∑ i, (x z i).toReal * Γ.localGame lam (Γ.discValue lam) z i j

end StochasticGame

end StochGameMemory


