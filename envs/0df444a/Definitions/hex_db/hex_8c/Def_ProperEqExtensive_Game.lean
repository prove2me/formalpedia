-- Prove2me | Definitions.hex_db.hex_8c.Def_ProperEqExtensive_Game
-- name    : ProperEqExtensive_Game
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:59:47.230818+00:00
-- url     : https://prove2.me/theorems/db8c6835-bfe2-5dee-b1d5-c9d829768c90
-- title:
--   Finite normal-form games, mixed profiles, best responses, ε-perfect and ε-proper responses and equilibria, perfect and proper equilibria; vertex games
-- statement:
--   A finite normal-form game (Definition 2.1) has players $\iota$, finite pure-strategy sets $S_i$ and utilities $u_i:S\to\mathbb R$; mixed strategies are probability vectors, a strategy is fully mixed if every weight is positive, and $u_i(\pi)=\sum_s(\prod_j\pi_j(s_j))u_i(s)$. $u_i(a,\pi_{-i})$ replaces $\pi_i$ by the pure strategy $a$. Best responses and Nash equilibria follow Definition 2.2. $\pi_i$ is an $\varepsilon$-perfect best response if it is fully mixed and $u_i(a,\pi_{-i})<u_i(a',\pi_{-i})\Rightarrow\pi_i(a)\le\varepsilon$ (Definition 2.3); it is an $\varepsilon$-proper best response if it is fully mixed and $u_i(a,\pi_{-i})<u_i(a',\pi_{-i})\Rightarrow\pi_i(a)\le\varepsilon\,\pi_i(a')$ (Definition 2.4, corrected direction). $\varepsilon$-perfect/proper equilibria are profiles of such responses; perfect/proper equilibria are limits $\pi^*=\lim\pi(t)$ of $\varepsilon(t)$-perfect/proper equilibria with $\varepsilon(t)>0$, $\varepsilon(t)\to0$ (Definition 2.5). For a finite set $V\subset\mathbb R^\kappa$ and $u\in\mathbb R^\kappa$, $x$ is an $\varepsilon$-proper best response (Definition 3.1) if $x=\sum_{s\in V}w(s)s$ for a full-support distribution $w$ on $V$ with $\langle u,s\rangle<\langle u,s'\rangle\Rightarrow w(s)\le\varepsilon w(s')$. A vertex game gives each player a finite vertex set $V_i$ and utilities on profiles of points; its normal-form game has pure strategies $V_i$, and a profile of points $x$ is a proper equilibrium if $x_i=\mathbb E_{s\sim\pi_i}s$ for a proper equilibrium $\pi$ (§2.1). It is a polytope game if each $V_i$ is nonempty and is the vertex set of $\mathrm{conv}\,V_i$ and each utility is affine in each player's point on $\prod_j\mathrm{conv}V_j$.
--
--   **Formalization Note** Definition 2.4 prints the conclusion as $\lambda_i(s'_i)\le\varepsilon\lambda_i(s_i)$ for $s_i$ worse than $s'_i$; this is reversed. The Lean uses the direction of Definition 3.1, of the sentence "every $\varepsilon$-proper best response is $\varepsilon$-perfect" right after it, and of every later proof (Lemmas 3.5, 3.6, Theorem 4.2). Definition 2.3's $u_i(s'_i,\lambda)$ is read as $u_i(s'_i,\lambda_{-i})$, as in Definitions 2.2 and 2.4. Limits are taken in the product topology on profiles; sequences have $\varepsilon(t)>0$ (the paper's perturbations are positive).
-- source:
--   Zhang, Anagnostides, Fragkia, Balcan and Sandholm, The Complexity of Proper Equilibrium in Extensive-Form and Polytope Games, arXiv:2602.10096v1, Definitions 2.1-2.5, pp. 4-5 (PDF 6-7); Definition 3.1, p. 7 (PDF 9); §2.1, p. 5 (PDF 7)

import Mathlib

open Filter Topology

noncomputable section

namespace ProperEqExtensive

open Classical

/-- arXiv:2602.10096v1, Definition 2.1, p. 4 (PDF 6): a finite normal-form game with players `ι`
(finite in every use) and pure-strategy sets `S i` (finite in every use); `u i s` is player `i`'s
utility at the pure profile `s`. -/
structure NFGame (ι : Type) (S : ι → Type) where
  u : ι → (∀ i, S i) → ℝ

/-- A mixed strategy on a finite set: nonnegative weights summing to one. -/
def IsMixed {α : Type} [Fintype α] (p : α → ℝ) : Prop :=
  (∀ a, 0 ≤ p a) ∧ ∑ a, p a = 1

/-- A fully mixed strategy: strictly positive weights summing to one. -/
def IsFullyMixed {α : Type} [Fintype α] (p : α → ℝ) : Prop :=
  (∀ a, 0 < p a) ∧ ∑ a, p a = 1

/-- The mixed strategy playing the pure strategy `a` with probability one. -/
def pureMixed {α : Type} (a : α) : α → ℝ := fun b => if b = a then 1 else 0

/-- The utility vector `u ∈ ℝ^d` against a strategy, `⟨u, s⟩ = ∑ k u[k] s[k]`. -/
def ip {κ : Type} [Fintype κ] (u s : κ → ℝ) : ℝ := ∑ k, u k * s k

namespace NFGame

variable {ι : Type} [Fintype ι] {S : ι → Type} [∀ i, Fintype (S i)]

/-- A mixed profile `π = (π_1, …, π_n) ∈ Δ(S_1) × ⋯ × Δ(S_n)`. -/
def IsMixedProfile (π : ∀ i, S i → ℝ) : Prop := ∀ i, IsMixed (π i)

/-- Expected utility `u_i(π) = E_{s ∼ π}[u_i(s)]` of a (product) mixed profile. -/
def expUtil (G : NFGame ι S) (i : ι) (π : ∀ j, S j → ℝ) : ℝ :=
  ∑ s : (∀ j, S j), (∏ j, π j (s j)) * G.u i s

/-- `u_i(a, π_{-i})`: player `i` deviates to the pure strategy `a`. -/
def devUtil (G : NFGame ι S) (i : ι) (a : S i) (π : ∀ j, S j → ℝ) : ℝ :=
  G.expUtil i (Function.update π i (pureMixed a))

/-- Definition 2.2: `π i` is a best response to `π_{-i}`. -/
def IsBestResponse (G : NFGame ι S) (i : ι) (π : ∀ j, S j → ℝ) : Prop :=
  ∀ a : S i, G.devUtil i a π ≤ G.expUtil i π

/-- Definition 2.2: Nash equilibrium. -/
def IsNash (G : NFGame ι S) (π : ∀ j, S j → ℝ) : Prop :=
  IsMixedProfile π ∧ ∀ i, G.IsBestResponse i π

/-- Definition 2.3 (with the notation repair `u_i(s'_i, λ_{-i})`): `π i` is an `ε`-perfect best
response to `π_{-i}`: fully mixed, and every strictly suboptimal pure strategy has probability at
most `ε`. -/
def IsEpsPerfectBR (G : NFGame ι S) (ε : ℝ) (i : ι) (π : ∀ j, S j → ℝ) : Prop :=
  IsFullyMixed (π i) ∧
    ∀ a a' : S i, G.devUtil i a π < G.devUtil i a' π → π i a ≤ ε

/-- Definition 2.4, corrected direction (as in Definition 3.1): `π i` is an `ε`-proper best
response to `π_{-i}`: fully mixed, and if `a` is strictly worse than `a'` against `π_{-i}` then
`π_i(a) ≤ ε · π_i(a')`. -/
def IsEpsProperBR (G : NFGame ι S) (ε : ℝ) (i : ι) (π : ∀ j, S j → ℝ) : Prop :=
  IsFullyMixed (π i) ∧
    ∀ a a' : S i, G.devUtil i a π < G.devUtil i a' π → π i a ≤ ε * π i a'

/-- Definition 2.5: an `ε`-perfect equilibrium (a fully mixed profile of `ε`-perfect responses). -/
def IsEpsPerfectEq (G : NFGame ι S) (ε : ℝ) (π : ∀ j, S j → ℝ) : Prop :=
  ∀ i, G.IsEpsPerfectBR ε i π

/-- Definition 2.5: an `ε`-proper equilibrium (a fully mixed profile of `ε`-proper responses). -/
def IsEpsProperEq (G : NFGame ι S) (ε : ℝ) (π : ∀ j, S j → ℝ) : Prop :=
  ∀ i, G.IsEpsProperBR ε i π

/-- Definition 2.5: a perfect equilibrium is a limit of `ε(t)`-perfect equilibria `π(t)` along
sequences `π(t) → π*`, `ε(t) → 0` with `ε(t) > 0`. -/
def IsPerfectEq (G : NFGame ι S) (πs : ∀ j, S j → ℝ) : Prop :=
  ∃ (πt : ℕ → ∀ j, S j → ℝ) (εt : ℕ → ℝ), (∀ t, 0 < εt t) ∧
    Tendsto εt atTop (𝓝 0) ∧ Tendsto πt atTop (𝓝 πs) ∧ ∀ t, G.IsEpsPerfectEq (εt t) (πt t)

/-- Definition 2.5: a (normal-form) proper equilibrium is a limit of `ε(t)`-proper equilibria
`π(t)` along sequences `π(t) → π*`, `ε(t) → 0` with `ε(t) > 0`. -/
def IsProperEq (G : NFGame ι S) (πs : ∀ j, S j → ℝ) : Prop :=
  ∃ (πt : ℕ → ∀ j, S j → ℝ) (εt : ℕ → ℝ), (∀ t, 0 < εt t) ∧
    Tendsto εt atTop (𝓝 0) ∧ Tendsto πt atTop (𝓝 πs) ∧ ∀ t, G.IsEpsProperEq (εt t) (πt t)

end NFGame

/-- arXiv:2602.10096v1, Definition 3.1, p. 7 (PDF 9): for a finite vertex set `V ⊂ ℝ^κ` (the pure
strategies of `X = conv V`) and a utility vector `u`, `x` is an `ε`-proper best response if
`x = E_{s∼w} s` for a full-support distribution `w` on `V` such that `⟨u,s⟩ < ⟨u,s'⟩` implies
`w(s) ≤ ε · w(s')`. -/
def IsEpsProperBRVert {κ : Type} [Fintype κ] (V : Finset (κ → ℝ)) (u : κ → ℝ) (ε : ℝ)
    (x : κ → ℝ) : Prop :=
  ∃ w : (κ → ℝ) → ℝ, (∀ s ∈ V, 0 < w s) ∧ ∑ s ∈ V, w s = 1 ∧ x = ∑ s ∈ V, w s • s ∧
    ∀ s ∈ V, ∀ s' ∈ V, ip u s < ip u s' → w s ≤ ε * w s'

/-- §2.1, p. 5 (PDF 7): a concise game whose player `i` has the finite pure-strategy set
`V i ⊂ ℝ^{κ i}` (the represented vertices) and utility `u i` on profiles of points. -/
structure VGame (ι : Type) (κ : ι → Type) where
  V : ∀ i, Finset (κ i → ℝ)
  u : ι → (∀ i, κ i → ℝ) → ℝ

namespace VGame

variable {ι : Type} [Fintype ι] {κ : ι → Type} [∀ i, Fintype (κ i)]

/-- The represented normal-form game: pure strategies of player `i` are the vertices `V i`. -/
def toNF (G : VGame ι κ) : NFGame ι (fun i => ↥(G.V i)) :=
  ⟨fun i s => G.u i (fun j => (s j : κ j → ℝ))⟩

/-- The expected point `E_{s ∼ π_i} s` of player `i`'s mixed strategy. -/
def expect (G : VGame ι κ) (π : ∀ i, ↥(G.V i) → ℝ) (i : ι) : κ i → ℝ :=
  ∑ s : ↥(G.V i), π i s • (s : κ i → ℝ)

/-- §2.1: a profile of points `x` is a (normal-form) proper equilibrium if `x = E_{s∼π} s` for a
proper equilibrium `π` of the represented normal-form game. -/
def IsProperEqPoint (G : VGame ι κ) (x : ∀ i, κ i → ℝ) : Prop :=
  ∃ π : ∀ i, ↥(G.V i) → ℝ, G.toNF.IsProperEq π ∧ ∀ i, x i = G.expect π i

/-- §2.1: `X = ∏ X_i` is a polytope game: each `V i` is nonempty and is exactly the vertex set of
`X_i = conv V i` (so `X_i` is a convex compact polytope), and each utility is multilinear on `X`:
affine in each player's point when the others' points lie in their polytopes. -/
def IsPolytopeGame (G : VGame ι κ) : Prop :=
  (∀ i, (G.V i).Nonempty) ∧
  (∀ i, ((G.V i : Set (κ i → ℝ))) = Set.extremePoints ℝ (convexHull ℝ (G.V i : Set (κ i → ℝ)))) ∧
  ∀ (i j : ι) (x : ∀ k, κ k → ℝ), (∀ k, x k ∈ convexHull ℝ (G.V k : Set (κ k → ℝ))) →
    ∀ y ∈ convexHull ℝ (G.V j : Set (κ j → ℝ)), ∀ z ∈ convexHull ℝ (G.V j : Set (κ j → ℝ)),
    ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      G.u i (Function.update x j (t • y + (1 - t) • z)) =
        t * G.u i (Function.update x j y) + (1 - t) * G.u i (Function.update x j z)

/-- Two-player identical interest: both players have the same utility. -/
def IsIdenticalInterest (G : VGame ι κ) : Prop := ∀ i j, G.u i = G.u j

end VGame

end ProperEqExtensive


