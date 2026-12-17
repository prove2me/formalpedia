-- Prove2me | Definitions.hex_97.hex_a9.Def_EqTransfers_Basic
-- name    : EqTransfers_Basic
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T20:59:57.967924+00:00
-- url     : https://prove2.me/theorems/97a9d95e-03bf-53a7-870b-24c45d91cbf1
-- title:
--   Finite games, social welfare and its gradient, projections onto simplices, polymatrix games
-- statement:
--   Players are $[N]$ (`Fin N`); player $i$ has a finite nonempty action set $A_i$; utilities $U_i:\times_j A_j\to\mathbb R$, and a game of the paper has $U_i\in[0,1]$ (`IsUnitGame`). Mixed strategies, profiles and $\mathbb E_{a\sim\pi}[U_i(a)]=\sum_a U_i(a)\prod_j\pi_j(a_j)$ (3.1) are the published AGT definitions.
--
--   1. `unilDev π i c`: player $i$ plays the pure action $c$, the others follow $\pi$, so $\mathbb E_{a\sim\pi}[U_k(c,a_{-i})]$ is the expected utility at this profile; `devProfile π T b`: the players of $T$ play the joint pure action $b$.
--   2. $A:=\max_i|A_i|$ (`maxActions`).
--   3. Euclidean geometry of $\times_i\mathbb R^{A_i}$: $\|x\|^2=\sum_i\sum_{a}x_i(a)^2$, $\langle x,y\rangle=\sum_i\sum_a x_i(a)y_i(a)$, and the block norm $\|v\|^2=\sum_a v(a)^2$.
--   4. Social welfare $SW(x)=\sum_j\mathbb E_{a\sim x}[U_j(a)]$, the multilinear polynomial (3.1) on all of $\times_i\mathbb R^{A_i}$, and its gradient $\nabla SW(x)$, whose $(i,a)$ coordinate is the Fréchet derivative of $SW$ at $x$ in the direction $e_{i,a}$.
--   5. $y=\mathrm{Proj}_{\times_i\Delta_{A_i}}(x)$: $y$ is a profile minimizing $\|y-x\|$ over profiles; `projSimplex v` is the Euclidean projection of one vector onto a simplex.
--   6. $\epsilon$-stationary point of $SW$: a profile $x$ with $\frac1\lambda\|\mathrm{Proj}(x+\lambda\nabla SW(x))-x\|\le\epsilon$ for every $\lambda>0$.
--   7. Polymatrix game (3.2): neighbour sets $N(i)\subseteq[N]\setminus\{i\}$ and pairwise utilities $U_{i,j}\in[0,1]$ ($j\in N(i)$) with $U_i(a)=\sum_{j\in N(i)}U_{i,j}(a_i,a_j)$ and $U_i\in[0,1]$; `IsSymmetricNbr`: $j\in N(i)\iff i\in N(j)$.
--
--   **Formalization Note** Mathlib's sup norm on Pi types is not used: every norm is Euclidean on the concatenated vector. The gradient is the genuine derivative of the polynomial (3.1), not a formula; it is the gradient of Lemma B.2.
-- source:
--   Liu, Farina and Ozdaglar, Equilibrium with Internal Transfers, arXiv:2606.20960v1, Section 3, pp. 5–6, (3.1)–(3.2), (Projection), (ε-Stationary Point); SW, p. 11

import Mathlib
import Definitions.hex_9d.hex_15.Def_agt_games

namespace EqTransfers

/-!
# Finite games, social welfare and its gradient, projections, polymatrix games

Liu, Farina and Ozdaglar, *Equilibrium with Internal Transfers*, arXiv:2606.20960v1, Section 3
(Preliminaries, pp. 5–6), the social welfare function `SW` (Lemma 5.2, p. 11; Lemma 5.7, p. 14)
and the polymatrix model (3.2) (p. 6).

**Formalization Note.**
* Players are `Fin N` (the paper's `[N]`); player `i`'s action set `A_i` is a finite nonempty
  type `S i`; a joint action is `s : ∀ i, S i`; utilities are `u : Fin N → (∀ i, S i) → ℝ`.
  The paper's standing assumption `U_i : A → [0,1]` is the separate predicate `IsUnitGame u`.
* Mixed strategies, profiles and the expected utility (3.1) are the published
  `AGT.IsLottery`, `AGT.IsMixedProfile`, `AGT.expectedPayoff` (`Definitions.Def_agt_games`):
  `AGT.expectedPayoff u π i = ∑_s (∏_j π_j(s_j)) · u i s`.
* `E_{a∼π}[U_i(â_i, a_{-i})]` is `AGT.expectedPayoff u (unilDev π i â_i) i`, where
  `unilDev π i â_i` replaces player `i`'s strategy by the point mass on `â_i`; a joint pure
  deviation of a set `T` of players to `b` is `devProfile π T b`.
* `A := max_i |A_i|` is `maxActions S`.
* The ambient space `×_i ℝ^{A_i}` is the type `∀ i, S i → ℝ`. Every norm and inner product of
  the paper on it is Euclidean on the concatenated vector: `sqNorm x = ∑_i ∑_a x_i(a)²`,
  `eNorm x = √(sqNorm x)`, `pInner x y = ∑_i ∑_a x_i(a) y_i(a)`, and for one block
  `blockSqNorm v = ∑_a v(a)²` (not Mathlib's sup norm on Pi types).
* `socialWelfare u x = ∑_j AGT.expectedPayoff u x j` is the multilinear polynomial
  `∑_s (∑_j u_j(s)) ∏_k x_k(s_k)` defined on the whole space `×_i ℝ^{A_i}` (not only on profiles).
  `gradSW u x` is its genuine Fréchet gradient: the coordinate `(i, a)` is the Fréchet derivative
  `fderiv ℝ (socialWelfare u) x` applied to the basis vector `e_{i,a}`. The Fréchet derivative does
  not depend on the choice of norm on this finite-dimensional space, and `socialWelfare u` is a
  polynomial, hence differentiable, so this is the ordinary partial derivative `∂SW/∂π_i(a_i)`.
* `IsProfileProj y x` says that `y` is the Euclidean projection `Proj_{×_i Δ_{A_i}}(x)`: a profile
  minimizing `sqNorm (y - x)` over all profiles (the minimizer exists and is unique, so this
  predicate determines `y`). `projSimplex v` is the projection of one block onto `Δ_α`, chosen
  as the (unique) minimizer.
* `IsEpsStationary u ε x` is the paper's (ε-Stationary Point) for `f = SW` on `Ω = ×_i Δ_{A_i}`:
  `x` is a profile and `(1/λ)‖Proj_Ω(x + λ∇SW(x)) − x‖ ≤ ε` for every `λ > 0`.
* Polymatrix game (3.2): neighbour sets `nbr i ⊆ [N] ∖ {i}` and pairwise utilities
  `V i j : S i → S j → ℝ` with values in `[0,1]` for `j ∈ nbr i`, such that
  `u i s = ∑_{j ∈ nbr i} V i j (s i) (s j)` and `u i s ∈ [0,1]` ("without loss of generality",
  p. 6). `i ∉ nbr i` reads "the two-player game between `i` and neighbor `j`" (p. 6). Values of
  `V i j` for `j ∉ nbr i` are irrelevant. `IsSymmetricNbr nbr` (`j ∈ N(i) ↔ i ∈ N(j)`) is a
  separate predicate, used only for Section 6.
-/

open Finset

variable {N : ℕ} {S : Fin N → Type*} [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]

/-- The point mass (pure strategy) on `b`. -/
def pureLottery {α : Type*} [DecidableEq α] (b : α) : α → ℝ :=
  fun a => if a = b then 1 else 0

/-- The uniform distribution on a finite type. -/
noncomputable def uniformLottery (α : Type*) [Fintype α] : α → ℝ :=
  fun _ => 1 / (Fintype.card α : ℝ)

/-- `A := max_{i ∈ [N]} |A_i|`, the size of the largest action set (p. 6). -/
def maxActions (S : Fin N → Type*) [∀ i, Fintype (S i)] : ℕ :=
  Finset.univ.sup (fun i => Fintype.card (S i))

/-- The paper's standing assumption on a finite game: every utility takes values in `[0,1]`
(p. 6). -/
def IsUnitGame (u : Fin N → (∀ i, S i) → ℝ) : Prop :=
  ∀ i s, 0 ≤ u i s ∧ u i s ≤ 1

/-- The profile in which player `i` plays the pure action `c` and everybody else follows `π`:
`E_{a∼π}[U_k(c, a_{-i})] = AGT.expectedPayoff u (unilDev π i c) k`. -/
def unilDev (π : ∀ i, S i → ℝ) (i : Fin N) (c : S i) : ∀ j, S j → ℝ :=
  Function.update π i (pureLottery c)

/-- The profile in which the players of `T` play the joint pure action `b` (restricted to `T`)
and everybody else follows `π`: `E_{a∼π}[U_k(b_T, a_{-T})] =
AGT.expectedPayoff u (devProfile π T b) k`. -/
def devProfile (π : ∀ i, S i → ℝ) (T : Finset (Fin N)) (b : ∀ i, S i) : ∀ j, S j → ℝ :=
  fun j => if j ∈ T then pureLottery (b j) else π j

/-- Squared Euclidean norm on `×_i ℝ^{A_i}`: `‖x‖² = ∑_i ∑_{a ∈ A_i} x_i(a)²`. -/
def sqNorm (x : ∀ i, S i → ℝ) : ℝ :=
  ∑ i, ∑ a, (x i a) ^ 2

/-- Euclidean norm on `×_i ℝ^{A_i}`. -/
noncomputable def eNorm (x : ∀ i, S i → ℝ) : ℝ :=
  Real.sqrt (sqNorm x)

/-- Euclidean inner product on `×_i ℝ^{A_i}`. -/
def pInner (x y : ∀ i, S i → ℝ) : ℝ :=
  ∑ i, ∑ a, x i a * y i a

/-- Squared Euclidean norm of one block `v ∈ ℝ^{A_i}`. -/
def blockSqNorm {α : Type*} [Fintype α] (v : α → ℝ) : ℝ :=
  ∑ a, (v a) ^ 2

/-- The social welfare `SW(x) = ∑_j E_{a∼x}[U_j(a)] = ∑_s (∑_j u_j(s)) ∏_k x_k(s_k)`,
as a polynomial on the whole space `×_i ℝ^{A_i}`. -/
def socialWelfare (u : Fin N → (∀ i, S i) → ℝ) (x : ∀ i, S i → ℝ) : ℝ :=
  ∑ j, AGT.expectedPayoff u x j

/-- The Euclidean gradient `∇SW(x)`: coordinate `(i, a)` is the Fréchet derivative of the
polynomial `socialWelfare u` at `x` in the direction of the basis vector `e_{i,a}`, i.e.
`∂SW(x)/∂x_i(a)`. -/
noncomputable def gradSW (u : Fin N → (∀ i, S i) → ℝ) (x : ∀ i, S i → ℝ) : ∀ i, S i → ℝ :=
  fun i a => fderiv ℝ (socialWelfare u) x (Pi.single i (Pi.single a (1 : ℝ)))

/-- `y = Proj_{×_i Δ_{A_i}}(x)`: `y` is a profile minimizing `½‖y − x‖²` over all profiles
(the minimizer exists and is unique). -/
def IsProfileProj (y x : ∀ i, S i → ℝ) : Prop :=
  AGT.IsMixedProfile y ∧ ∀ z, AGT.IsMixedProfile z → sqNorm (y - x) ≤ sqNorm (z - x)

/-- The Euclidean projection `Proj_{Δ_α}(v)` of a vector onto the probability simplex: the
(unique) lottery minimizing `∑_a (y a − v a)²`. -/
noncomputable def projSimplex {α : Type*} [Fintype α] (v : α → ℝ) : α → ℝ :=
  Classical.epsilon (fun y : α → ℝ =>
    AGT.IsLottery y ∧ ∀ z, AGT.IsLottery z → ∑ a, (y a - v a) ^ 2 ≤ ∑ a, (z a - v a) ^ 2)

/-- (ε-Stationary Point), p. 6, for `f = SW` on `Ω = ×_i Δ_{A_i}`: `x ∈ Ω` and for every `λ > 0`,
`(1/λ)‖Proj_Ω(x + λ∇SW(x)) − x‖ ≤ ε`. -/
def IsEpsStationary (u : Fin N → (∀ i, S i) → ℝ) (ε : ℝ) (x : ∀ i, S i → ℝ) : Prop :=
  AGT.IsMixedProfile x ∧
    ∀ lam : ℝ, 0 < lam → ∀ y, IsProfileProj y (x + lam • gradSW u x) →
      (1 / lam) * eNorm (y - x) ≤ ε

/-- A polymatrix game (3.2), p. 6: `u i s = ∑_{j ∈ N(i)} U_{i,j}(s_i, s_j)` with
`N(i) ⊆ [N] ∖ {i}`, `U_{i,j} ∈ [0,1]` for `j ∈ N(i)`, and `U_i ∈ [0,1]`. -/
def IsPolymatrix (u : Fin N → (∀ i, S i) → ℝ) (nbr : Fin N → Finset (Fin N))
    (V : ∀ i j, S i → S j → ℝ) : Prop :=
  (∀ i, i ∉ nbr i) ∧
    (∀ i, ∀ j ∈ nbr i, ∀ a b, 0 ≤ V i j a b ∧ V i j a b ≤ 1) ∧
    (∀ i s, u i s = ∑ j ∈ nbr i, V i j (s i) (s j)) ∧
    IsUnitGame u

/-- The neighbour relation is symmetric: `j ∈ N(i) ↔ i ∈ N(j)` (the convention of Section 6). -/
def IsSymmetricNbr (nbr : Fin N → Finset (Fin N)) : Prop :=
  ∀ i j, j ∈ nbr i ↔ i ∈ nbr j

end EqTransfers


