-- Prove2me | Definitions.hex_0c.hex_45.Def_AlgoMonoculture_Strategies
-- name    : AlgoMonoculture_Strategies
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:00:54.60513+00:00
-- url     : https://prove2.me/theorems/0c455088-57b9-580d-804f-352d543b8dfd
-- title:
--   Definition 1 — uniform strategy, neutral strategies and profiles, anonymous profiles
-- statement:
--   Let $A$ be a finite action set with $n=|A|$ elements.
--
--   - The **uniform strategy** puts probability $1/n$ on every action.
--   - **Definition 1.** A strategy $\sigma$ is **neutral** if it does not depend on how the actions are labelled: $\sigma(\pi(a))=\sigma(a)$ for every permutation $\pi$ of $A$ and every $a\in A$.
--   - A strategy profile $(\sigma_1,\sigma_2)$ is **neutral** if relabelling the actions by any permutation $\pi$ leaves both strategies unchanged. Both players share the same labels, so a single $\pi$ acts on both: $\sigma_1(\pi(a))=\sigma_1(a)$ and $\sigma_2(\pi(a))=\sigma_2(a)$ for every $\pi$ and $a$.
--   - A strategy profile $(\sigma_1,\sigma_2)$ is **anonymous** if it does not depend on the player labels, that is, $\sigma_1=\sigma_2$.
--
--   **Formalization Note.** Neither neutrality nor anonymity is defined through the uniform strategy. The fact that the uniform profile is the only neutral profile is Proposition 1.
-- source:
--   Gonzalo Ballestero, Hadi Hosseini, Samarth Khanna and Ran I. Shorrer, Strategic Algorithmic Monoculture: Experimental Evidence from Coordination Games, arXiv:2604.09502v3, Definition 1, p. 8 (PDF 9)

import Mathlib

namespace AlgoMonoculture

variable {A : Type*} [Fintype A]

/-- The uniform distribution over the finite action set `A`, `σ(a) = 1/n` with `n = |A|`
("uniform randomization", arXiv:2604.09502v3, Propositions 1-3, p. 8, PDF 9). -/
noncomputable def uniform (A : Type*) [Fintype A] : A → ℝ :=
  fun _ => 1 / (Fintype.card A : ℝ)

/-- Definition 1 (p. 8, PDF 9): a strategy `σ` (a probability vector on `A`) is *neutral* if it is
independent of the relabeling of actions: `σ ∘ π = σ` for every permutation `π` of `A`. -/
def IsNeutral (σ : A → ℝ) : Prop :=
  ∀ π : Equiv.Perm A, ∀ a : A, σ (π a) = σ a

/-- A strategy profile `(σ₁, σ₂)` is neutral if it is independent of the relabeling of actions:
relabeling the actions by any permutation `π` of `A` (the same for both players, as the labels are
common) leaves both strategies unchanged. -/
def IsNeutralProfile (σ₁ σ₂ : A → ℝ) : Prop :=
  ∀ π : Equiv.Perm A, ∀ a : A, σ₁ (π a) = σ₁ a ∧ σ₂ (π a) = σ₂ a

/-- Definition 1 (p. 8, PDF 9): a strategy profile `(σ₁, σ₂)` is *anonymous* if it is independent
of the player labels: swapping the players leaves it unchanged, i.e. `σ₁ = σ₂`. -/
def IsAnonymous (σ₁ σ₂ : A → ℝ) : Prop :=
  σ₁ = σ₂

end AlgoMonoculture


