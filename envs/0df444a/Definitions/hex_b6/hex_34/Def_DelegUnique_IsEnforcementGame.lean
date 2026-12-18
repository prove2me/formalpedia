-- Prove2me | Definitions.hex_b6.hex_34.Def_DelegUnique_IsEnforcementGame
-- name    : DelegUnique_IsEnforcementGame
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:56:32.424506+00:00
-- url     : https://prove2.me/theorems/b634b0e5-a0ff-509c-ba33-e5c4cabc8e85
-- title:
--   Pure and strict Nash equilibria, enforcement games, affine and strategic equivalence, local potential, symmetric games
-- statement:
--   These notions are pointwise in the utilities and are stated for arbitrary action sets (finite or measurable).
--
--   - A **pure Nash equilibrium** $a^*$: $u_i(b, a^*_{-i}) \le u_i(a^*)$ for all $i, b$. A **strict Nash equilibrium** (p. 10): $u_i(a^*) > u_i(a_i, a^*_{-i})$ for all $i$ and $a_i \ne a^*_i$.
--   - **Definition 3.1** (p. 13): $H = (A, v)$ is an **enforcement game** with self-enforcing profile $a^*$ if $v_i(a^*) = 0$, $v_i(a^*_i, a_{-i}) \ge 0$ for all $i$ and $a_{-i}$, and $\sum_i v_i(a) < 0$ for all $a \ne a^*$.
--   - **Affine equivalence** (p. 13): $v_i(a) = \gamma_i (u_i(a) + \beta_i)$ with $\gamma_i > 0$, $\beta_i \in \mathbb R$.
--   - **Strategic equivalence** (p. 16): $v_i(a_i, a_{-i}) = \gamma_i (u_i(a_i, a_{-i}) + \beta_i(a_{-i}))$ with $\gamma_i > 0$ and arbitrary $\beta_i : A_{-i} \to \mathbb R$, $A_{-i} = \prod_{j \ne i} A_j$.
--   - The **local potential** (4.1), p. 17: $\Phi(a) = \sum_i \gamma_i (u_i(a_i, a_{-i}) - u_i(a^*_i, a_{-i}))$.
--   - The game $G'$ of (4.3), p. 18: $u'_i(a) = u_i(a) - u_i(a^*_i, a_{-i})$.
--   - A **symmetric game** (used on pp. 16, 24, not defined in the paper; the standard definition): all players share the action set $S$, and $u_{\sigma(i)}(a_{\sigma^{-1}(1)}, \dots, a_{\sigma^{-1}(n)}) = u_i(a)$ for every permutation $\sigma$ of the players, every $i$ and every profile $a$.
-- source:
--   Fedor Sandomirskiy and Ben Wincelberg, Delegation in Strategic Environments and Equilibrium Uniqueness, arXiv:2602.21470v1, Section 3, pp. 10, 13; Section 4, pp. 16–18

import Mathlib

/-!
# Pure Nash equilibria, enforcement games, affine and strategic equivalence

Sandomirskiy and Wincelberg, arXiv:2602.21470v1: strict Nash equilibrium (Section 3, p. 10),
Definition 3.1 (enforcement game, p. 13), affine equivalence (p. 13), strategic equivalence
(Section 4, p. 16), the local potential `Φ` of (4.1) (p. 17), the game `G'` of (4.3) (p. 18), and
symmetric games (used on pp. 16, 24; not defined in the paper).

These notions are pointwise in the utilities, so they are stated for arbitrary action types
(finite or measurable): players form a finite type `ι`, an action profile is `a : ∀ i, A i`, a
game is `u : ι → (∀ i, A i) → ℝ`, and `(b, a_{-i})` is `Function.update a i b`.
-/

namespace DelegUnique

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*}

/-- A pure Nash equilibrium: `u_i(b, a*_{-i}) ≤ u_i(a*)` for every player `i` and action `b`. -/
def IsPureNE (u : ι → (∀ i, A i) → ℝ) (a : ∀ i, A i) : Prop :=
  ∀ (i : ι) (b : A i), u i (Function.update a i b) ≤ u i a

/-- A **strict Nash equilibrium** (p. 10): `u_i(a*) > u_i(a_i, a*_{-i})` for all `i` and
`a_i ≠ a*_i`. -/
def IsStrictNE (u : ι → (∀ i, A i) → ℝ) (a : ∀ i, A i) : Prop :=
  ∀ (i : ι) (b : A i), b ≠ a i → u i (Function.update a i b) < u i a

/-- **Definition 3.1** (p. 13). `v` is an enforcement game with self-enforcing profile `a*`:
`v_i(a*) = 0`, `v_i(a*_i, a_{-i}) ≥ 0` for all `i` and `a_{-i}`, and `∑_i v_i(a) < 0` for all
`a ≠ a*`. -/
def IsEnforcementGame (v : ι → (∀ i, A i) → ℝ) (aStar : ∀ i, A i) : Prop :=
  (∀ i, v i aStar = 0) ∧
    (∀ (i : ι) (a : ∀ j, A j), 0 ≤ v i (Function.update a i (aStar i))) ∧
    ∀ a : ∀ j, A j, a ≠ aStar → ∑ i, v i a < 0

/-- **Affine equivalence** (p. 13): `v_i(a) = γ_i (u_i(a) + β_i)` for constants `γ_i > 0` and
`β_i ∈ ℝ`. -/
def AffEquiv (u v : ι → (∀ i, A i) → ℝ) : Prop :=
  ∃ γ β : ι → ℝ, (∀ i, 0 < γ i) ∧ ∀ (i : ι) (a : ∀ j, A j), v i a = γ i * (u i a + β i)

/-- **Strategic equivalence** (p. 16): `v_i(a_i, a_{-i}) = γ_i (u_i(a_i, a_{-i}) + β_i(a_{-i}))`
with `γ_i > 0` and an arbitrary `β_i : A_{-i} → ℝ`, where `A_{-i} = ∏_{j ≠ i} A_j`. -/
def StratEquiv (u v : ι → (∀ i, A i) → ℝ) : Prop :=
  ∃ (γ : ι → ℝ) (β : ∀ i : ι, ((j : {j : ι // j ≠ i}) → A j.1) → ℝ), (∀ i, 0 < γ i) ∧
    ∀ (i : ι) (a : ∀ j, A j), v i a = γ i * (u i a + β i (fun j => a j.1))

/-- The **local potential** at `a*` with weights `γ` ((4.1), p. 17):
`Φ(a) = ∑_i γ_i (u_i(a_i, a_{-i}) − u_i(a*_i, a_{-i}))`. -/
def localPotential (u : ι → (∀ i, A i) → ℝ) (γ : ι → ℝ) (aStar a : ∀ i, A i) : ℝ :=
  ∑ i, γ i * (u i a - u i (Function.update a i (aStar i)))

/-- The game `G' = (A, u')` of (4.3), p. 18: `u'_i(a) = u_i(a) − u_i(a*_i, a_{-i})`. -/
def transformedGame (u : ι → (∀ i, A i) → ℝ) (aStar : ∀ i, A i) : ι → (∀ i, A i) → ℝ :=
  fun i a => u i a - u i (Function.update a i (aStar i))

/-- A **symmetric game** (standard definition; the paper uses the notion on pp. 16 and 24 without
defining it): all players share the action set `S`, and for every permutation `σ` of the players,
every player `i` and every profile `a`, `u_{σ(i)}(a_{σ⁻¹(1)}, …, a_{σ⁻¹(n)}) = u_i(a)`: the player
who takes over `i`'s action under the relabelling gets `i`'s utility. -/
def IsSymmetric {S : Type*} (u : ι → (ι → S) → ℝ) : Prop :=
  ∀ (σ : Equiv.Perm ι) (i : ι) (a : ι → S), u (σ i) (a ∘ σ.symm) = u i a

end DelegUnique


