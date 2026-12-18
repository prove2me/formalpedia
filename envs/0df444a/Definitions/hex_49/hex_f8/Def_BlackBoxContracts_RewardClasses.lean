-- Prove2me | Definitions.hex_49.hex_f8.Def_BlackBoxContracts_RewardClasses
-- name    : BlackBoxContracts_RewardClasses
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:35:21.856481+00:00
-- url     : https://prove2.me/theorems/49f8e9fe-c864-5a71-add8-8beef0c93a53
-- title:
--   Classes of reward functions: normalized, monotone, XOS, submodular, subadditive, supermodular, gross substitutes (§2)
-- statement:
--   Section 2, pp. 9, 11–12. For $f:2^T\to\mathbb R$: normalized $f(\emptyset)=0$; monotone; non-negative; XOS: $f(S)=\max_\ell\sum_{j\in S}a_\ell(j)$ for finitely many additive functions with $a_\ell(j)\ge0$; submodular (as printed): $f(j\mid S)\ge f(j\mid S')$ for $S\subseteq S'$ and every $j$; subadditive: $f(S\cup S')\le f(S)+f(S')$; supermodular: $f(j\mid S)\le f(j\mid S')$ for $S\subseteq S'$ and $j\notin S'$ (the printed definition allows every $j\in A$, which with monotonicity makes $f$ constant; corrected to $j\notin S'$); gross substitutes as printed on p. 11: for prices $0\le p\le q$ and a demand set $S$ at $p$ there is a demand set at $q$ containing $\{j\in S: q_j\le p_j\}$.
-- source:
--   arXiv:2511.19358v1, Section 2 (classes of reward functions), pp. 11–12

import Mathlib

set_option autoImplicit false

namespace BlackBoxContracts

/-!
Classes of reward functions `f : 2^A → ℝ` (arXiv:2511.19358v1, §2, pp. 9, 11–12) and the standing
assumptions on rewards (p. 9: "We generally assume that the reward function is monotone
(non-decreasing) and normalized so that f(∅) = 0"; `f : 2^A → ℝ_{≥0}`).
-/

variable {T : Type*} [DecidableEq T]

/-- `f(∅) = 0`. -/
def IsNormalized (f : Finset T → ℝ) : Prop := f ∅ = 0

/-- `f` is monotone (non-decreasing): `S ⊆ S' → f(S) ≤ f(S')`. -/
def IsMonotone (f : Finset T → ℝ) : Prop := ∀ S S' : Finset T, S ⊆ S' → f S ≤ f S'

/-- `f` takes values in `ℝ_{≥0}`. -/
def IsNonneg (f : Finset T → ℝ) : Prop := ∀ S, 0 ≤ f S

/-- **XOS** (p. 12): there is a (finite, nonempty) collection of additive functions
`a_ℓ(S) = ∑_{j ∈ S} a_ℓ(j)` with non-negative values `a_ℓ(j) ≥ 0` such that
`f(S) = max_ℓ a_ℓ(S)` for every `S`. (The maximum is attained, which forces the collection to be
nonempty.) -/
def IsXOS (f : Finset T → ℝ) : Prop :=
  ∃ (k : ℕ) (a : Fin k → T → ℝ), (∀ l j, 0 ≤ a l j) ∧
    ∀ S : Finset T, (∀ l, ∑ j ∈ S, a l j ≤ f S) ∧ ∃ l, f S = ∑ j ∈ S, a l j

/-- **Submodular** (p. 12, as printed): for every `S ⊆ S'` and every action `j`,
`f(j | S) ≥ f(j | S')`, where `f(j | S) = f(S ∪ {j}) − f(S)`. -/
def IsSubmodular (f : Finset T → ℝ) : Prop :=
  ∀ (S S' : Finset T) (j : T), S ⊆ S' → f (insert j S') - f S' ≤ f (insert j S) - f S

/-- **Subadditive** (p. 12): `f(S) + f(S') ≥ f(S ∪ S')`. -/
def IsSubadditive (f : Finset T → ℝ) : Prop :=
  ∀ S S' : Finset T, f (S ∪ S') ≤ f S + f S'

/-- **Supermodular** (p. 12, corrected): for every `S ⊆ S'` and every action `j ∉ S'`,
`f(j | S) ≤ f(j | S')`. The printed definition quantifies over every `j ∈ A`; for `j ∈ S' ∖ S` it
would force `f(j | S) ≤ 0`, which together with monotonicity makes `f` constant. -/
def IsSupermodular (f : Finset T → ℝ) : Prop :=
  ∀ (S S' : Finset T) (j : T), S ⊆ S' → j ∉ S' → f (insert j S) - f S ≤ f (insert j S') - f S'

/-- `S` is a demand set of `f` at the prices `p`: it maximizes `f(S) − ∑_{j ∈ S} p_j`. -/
def IsDemandSetR (f : Finset T → ℝ) (p : T → ℝ) (S : Finset T) : Prop :=
  ∀ S' : Finset T, f S' - ∑ j ∈ S', p j ≤ f S - ∑ j ∈ S, p j

/-- **Gross substitutes** (p. 11): for any two price vectors `p ≤ q ∈ ℝ^m_+` and any
`S ∈ argmax_{S'} (f(S') − ∑_{j ∈ S'} p_j)` there is `T' ∈ argmax_{T''} (f(T'') − ∑_{j ∈ T''} q_j)`
with `{j ∈ S | q_j ≤ p_j} ⊆ T'`. -/
def IsGrossSubstitutes (f : Finset T → ℝ) : Prop :=
  ∀ p q : T → ℝ, (∀ j, 0 ≤ p j) → (∀ j, p j ≤ q j) → ∀ S : Finset T, IsDemandSetR f p S →
    ∃ U : Finset T, S.filter (fun j => q j ≤ p j) ⊆ U ∧ IsDemandSetR f q U

end BlackBoxContracts


