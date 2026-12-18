-- Prove2me | Definitions.hex_39.hex_1b.Def_DelegUnique_CCE
-- name    : DelegUnique_CCE
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:56:26.523261+00:00
-- url     : https://prove2.me/theorems/391b7f24-72bd-5ec7-93de-b9b49dcdbf78
-- title:
--   Finite games: distributions, CCE, CE, IRCP, Nash and quasi-strict Nash equilibria
-- statement:
--   A finite game has a finite set of players $N$ (here any finite type), finite action sets $A_i$ and utilities $u_i : A \to \mathbb R$ on $A = \prod_i A_i$; $(a'_i, a_{-i})$ is the profile $a$ with $i$'s action replaced by $a'_i$. A distribution on a finite set is a nonnegative weight function summing to one; $\Delta(A)$ is the set of distributions on $A$.
--
--   - **CCE** (p. 7): $\mu \in \Delta(A)$ with $\sum_a \mu(a) u_i(a) \ge \sum_a \mu(a) u_i(a'_i, a_{-i})$ for every $i$ and $a'_i \in A_i$.
--   - **CE** (p. 8): $\mu \in \Delta(A)$ with $\sum_{a_{-i}} \mu(a_i, a_{-i})\,[u_i(a_i, a_{-i}) - u_i(a'_i, a_{-i})] \ge 0$ for every $i$ and $a_i, a'_i \in A_i$.
--   - **IRCP** (p. 8): $\mu \in \Delta(A)$ with $\sum_a \mu(a) u_i(a) \ge \max_{\nu \in \Delta(A_i)} \min_{a_{-i}} \sum_{a_i} \nu(a_i) u_i(a_i, a_{-i})$ for every $i$ (mixed own strategies, pure opponent profiles). It is written as: every level $c$ that some $\nu \in \Delta(A_i)$ guarantees against all pure $a_{-i}$ is at most $i$'s expected utility under $\mu$; for finite games this is the same condition.
--   - **Point masses** $\delta_a$, pure lotteries, support sizes $|\mathrm{supp}\,\nu_i|$, mixed-strategy profiles and **product distributions** $\nu_1 \times \cdots \times \nu_n$.
--   - **Nash equilibria** $\mathrm{NE}(G) \subseteq \Delta(A)$ (p. 9): product distributions of mixed-strategy profiles at which no player gains by deviating unilaterally to a pure action.
--   - **Quasi-strict Nash equilibrium** (p. 25): a Nash equilibrium $\nu$ with $\sum_a \nu(a) u_i(a) > \sum_a \nu(a) u_i(b_i, a_{-i})$ for every $i$ and every $b_i \notin \mathrm{supp}(\nu_i)$.
-- source:
--   Fedor Sandomirskiy and Ben Wincelberg, Delegation in Strategic Environments and Equilibrium Uniqueness, arXiv:2602.21470v1, Section 2, pp. 7–9; Section 4, p. 25

import Mathlib

/-!
# Finite games: distributions, CCE, CE, IRCP and Nash equilibria

Sandomirskiy and Wincelberg, *Delegation in Strategic Environments and Equilibrium Uniqueness*,
arXiv:2602.21470v1, Section 2, pp. 7–9 (CCE, CE, IRCP, NE), Section 3, p. 10 (strict Nash
equilibrium), Section 4, p. 25 (quasi-strict Nash equilibrium).

Players form a finite type `ι` (the paper's `N = {1, …, n}`); player `i` has the finite action
type `A i`; an action profile is `a : ∀ i, A i`; a game is a utility profile
`u : ι → (∀ i, A i) → ℝ`. The profile `(a'_i, a_{-i})` is `Function.update a i a'_i`.
A distribution on a finite type is a nonnegative real function summing to one.
-/

namespace DelegUnique

open Finset

noncomputable section

/-- A probability distribution on a finite type: nonnegative weights summing to one
(`Δ(X)`, p. 7). -/
def IsDist {X : Type*} [Fintype X] (μ : X → ℝ) : Prop :=
  (∀ x, 0 ≤ μ x) ∧ ∑ x, μ x = 1

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {A : ι → Type*} [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]

/-- Player `i`'s expected utility `∑_a μ(a) u_i(a)` under `μ ∈ Δ(A)`. -/
def expU (u : ι → (∀ i, A i) → ℝ) (μ : (∀ i, A i) → ℝ) (i : ι) : ℝ :=
  ∑ a, μ a * u i a

/-- Player `i`'s expected utility `∑_a μ(a) u_i(b, a_{-i})` when it always plays the fixed action
`b` while the others play according to `μ`. -/
def devU (u : ι → (∀ i, A i) → ℝ) (μ : (∀ i, A i) → ℝ) (i : ι) (b : A i) : ℝ :=
  ∑ a, μ a * u i (Function.update a i b)

/-- **Coarse correlated equilibria** (p. 7): `μ ∈ Δ(A)` with
`∑_a μ(a) u_i(a) ≥ ∑_a μ(a) u_i(a'_i, a_{-i})` for every player `i` and every `a'_i ∈ A_i`. -/
def CCE (u : ι → (∀ i, A i) → ℝ) : Set ((∀ i, A i) → ℝ) :=
  {μ | IsDist μ ∧ ∀ (i : ι) (b : A i), devU u μ i b ≤ expU u μ i}

/-- **Correlated equilibria** (p. 8): `μ ∈ Δ(A)` with
`∑_{a_{-i}} μ(a_i, a_{-i}) u_i(a_i, a_{-i}) ≥ ∑_{a_{-i}} μ(a_i, a_{-i}) u_i(a'_i, a_{-i})` for every
player `i` and all `a_i, a'_i ∈ A_i`; the sum over `a_{-i}` is the sum over the profiles `a` with
`a i = a_i`. -/
def CE (u : ι → (∀ i, A i) → ℝ) : Set ((∀ i, A i) → ℝ) :=
  {μ | IsDist μ ∧ ∀ (i : ι) (r t : A i),
    0 ≤ ∑ a ∈ univ.filter (fun a : ∀ j, A j => a i = r),
      μ a * (u i a - u i (Function.update a i t))}

/-- `∑_{a_i} ν(a_i) u_i(a_i, a_{-i})`: player `i` plays the mixed strategy `ν ∈ Δ(A_i)` against
the pure profile `a_{-i}` of the others (the `i`-th coordinate of `a` is ignored). -/
def mixedAgainst (u : ι → (∀ i, A i) → ℝ) (i : ι) (ν : A i → ℝ) (a : ∀ j, A j) : ℝ :=
  ∑ b, ν b * u i (Function.update a i b)

/-- The mixed strategy `ν ∈ Δ(A_i)` guarantees player `i` the level `c` against every pure profile
of the others: `min_{a_{-i}} ∑_{a_i} ν(a_i) u_i(a_i, a_{-i}) ≥ c`. -/
def Guarantees (u : ι → (∀ i, A i) → ℝ) (i : ι) (ν : A i → ℝ) (c : ℝ) : Prop :=
  IsDist ν ∧ ∀ a : ∀ j, A j, c ≤ mixedAgainst u i ν a

/-- **Individually rational correlated profiles** (p. 8): `μ ∈ Δ(A)` with
`∑_a μ(a) u_i(a) ≥ max_{ν ∈ Δ(A_i)} min_{a_{-i}} ∑_{a_i} ν(a_i) u_i(a_i, a_{-i})` for every `i`.
Written without the max–min value: every level `c` that some mixed strategy of `i` guarantees
against all pure profiles of the others is at most `i`'s expected utility under `μ`. -/
def IRCP (u : ι → (∀ i, A i) → ℝ) : Set ((∀ i, A i) → ℝ) :=
  {μ | IsDist μ ∧ ∀ (i : ι) (ν : A i → ℝ) (c : ℝ), Guarantees u i ν c → c ≤ expU u μ i}

/-- The point mass `δ_a ∈ Δ(A)` at the pure profile `a`. -/
def pureDist (a : ∀ i, A i) : (∀ i, A i) → ℝ :=
  fun b => if b = a then 1 else 0

/-- The point mass at an action `b`: the pure strategy `b` as a mixed strategy. -/
def pureLottery {X : Type*} [DecidableEq X] (b : X) : X → ℝ :=
  fun x => if x = b then 1 else 0

/-- A mixed strategy is pure: it is a point mass. -/
def IsPureLottery {X : Type*} [DecidableEq X] (p : X → ℝ) : Prop :=
  ∃ b, p = pureLottery b

/-- The support size `|supp ν_i|` of a mixed strategy. -/
def supportCard {X : Type*} (p : X → ℝ) : ℕ :=
  Set.ncard {x | p x ≠ 0}

/-- A mixed-strategy profile: `ν_i ∈ Δ(A_i)` for every player. -/
def IsMixedProfile (ν : ∀ i, A i → ℝ) : Prop :=
  ∀ i, IsDist (ν i)

/-- The product distribution `ν_1 × ⋯ × ν_n ∈ Δ(A)`: `a ↦ ∏_i ν_i(a_i)`. -/
def productDist (ν : ∀ i, A i → ℝ) : (∀ i, A i) → ℝ :=
  fun a => ∏ i, ν i (a i)

/-- **Nash equilibria** `NE(G) ⊆ Δ(A)` (p. 9): the product distributions `ν_1 × ⋯ × ν_n` of
mixed-strategy profiles at which no player gains by a unilateral deviation to a pure action. -/
def NE (u : ι → (∀ i, A i) → ℝ) : Set ((∀ i, A i) → ℝ) :=
  {μ | ∃ ν : ∀ i, A i → ℝ, IsMixedProfile ν ∧ μ = productDist ν ∧
    ∀ (i : ι) (b : A i), devU u μ i b ≤ expU u μ i}

/-- **Quasi-strict Nash equilibrium** (p. 25): `ν = ν_1 × ⋯ × ν_n` is a Nash equilibrium and every
deviation outside the support is strictly worse,
`∑_a ν(a) u_i(a) > ∑_a ν(a) u_i(b_i, a_{-i})` for all `i` and `b_i ∉ supp(ν_i)`. -/
def IsQuasiStrictNE (u : ι → (∀ i, A i) → ℝ) (ν : ∀ i, A i → ℝ) : Prop :=
  IsMixedProfile ν ∧ productDist ν ∈ NE u ∧
    ∀ (i : ι) (b : A i), ν i b = 0 → devU u (productDist ν) i b < expU u (productDist ν) i

end

end DelegUnique


