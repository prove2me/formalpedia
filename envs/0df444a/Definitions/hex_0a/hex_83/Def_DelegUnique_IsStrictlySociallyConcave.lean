-- Prove2me | Definitions.hex_0a.hex_83.Def_DelegUnique_IsStrictlySociallyConcave
-- name    : DelegUnique_IsStrictlySociallyConcave
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:56:31.094716+00:00
-- url     : https://prove2.me/theorems/0a833175-16b3-543e-bb57-59235ec4d61b
-- title:
--   Strictly socially concave games
-- statement:
--   A game with action sets $A_i = K_i \subseteq \mathbb R^d$ is **strictly socially concave** (p. 26, after Even-Dar, Mansour and Nadav 2009) if each $K_i$ is nonempty, compact and convex, the welfare $\sum_i u_i(a)$ is strictly concave on $A = \prod_i K_i$, and every $u_i$ is continuous on $A$ and, for every fixed $a_i \in K_i$, convex in $a_{-i}$. Utilities are given on all of $(\mathbb R^d)^N$ and only their values on $A$ matter; the game on the subtypes $K_i$ (with the Borel $\sigma$-algebra of $\mathbb R^d$ restricted to them) has the utilities $a \mapsto u_i(a)$.
-- source:
--   Fedor Sandomirskiy and Ben Wincelberg, Delegation in Strategic Environments and Equilibrium Uniqueness, arXiv:2602.21470v1, Section 4, p. 26

import Mathlib

/-!
# Strictly socially concave games

Sandomirskiy and Wincelberg, arXiv:2602.21470v1, Section 4, p. 26 (after Even-Dar, Mansour and
Nadav, 2009). Player `i`'s action set is `K i ⊆ ℝ^d`; utilities `U i` are given on all profiles
`x : ι → ℝ^d` and only their values on `A = ∏_i K_i` matter.
-/

namespace DelegUnique

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ℕ}

/-- A **strictly socially concave game** (p. 26): each `A_i = K_i` is a nonempty compact convex
subset of `ℝ^d`; the utilitarian welfare `∑_i u_i(a)` is strictly concave in `a ∈ A`; every
`u_i(a_i, a_{-i})` is continuous in `a ∈ A` and, for each fixed `a_i ∈ A_i`, convex in
`a_{-i} ∈ A_{-i}` (written as convexity on `A` of `a ↦ u_i(z, a_{-i})` for each `z ∈ K_i`, a
function that does not depend on `a_i`). -/
def IsStrictlySociallyConcave (K : ι → Set (Fin d → ℝ)) (U : ι → (ι → Fin d → ℝ) → ℝ) : Prop :=
  (∀ i, (K i).Nonempty ∧ IsCompact (K i) ∧ Convex ℝ (K i)) ∧
    StrictConcaveOn ℝ (Set.univ.pi K) (fun x => ∑ i, U i x) ∧
    (∀ i, ContinuousOn (U i) (Set.univ.pi K)) ∧
    ∀ i, ∀ z ∈ K i, ConvexOn ℝ (Set.univ.pi K) (fun x => U i (Function.update x i z))

/-- The game on the action sets `K i` (as subtypes, with the Borel σ-algebra of `ℝ^d` restricted
to them) whose utilities are those of `U`. -/
def restrictGame (K : ι → Set (Fin d → ℝ)) (U : ι → (ι → Fin d → ℝ) → ℝ) :
    ι → (∀ i, K i) → ℝ :=
  fun i a => U i (fun j => (a j : Fin d → ℝ))

end DelegUnique


