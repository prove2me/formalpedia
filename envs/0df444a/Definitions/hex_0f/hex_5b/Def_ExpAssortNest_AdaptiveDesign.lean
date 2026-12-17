-- Prove2me | Definitions.hex_0f.hex_5b.Def_ExpAssortNest_AdaptiveDesign
-- name    : ExpAssortNest_AdaptiveDesign
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T22:07:35.524605+00:00
-- url     : https://prove2.me/theorems/0f5bbca1-c57e-59e4-868b-667ac12ba931
-- title:
--   Definition 2 / Theorem 11 — adaptive designs that enable nest identification
-- statement:
--   An adaptive design of $T$ experiments chooses $S_{t+1}\subseteq[n]$ as a function of the observations $\phi(\cdot,S_1),\dots,\phi(\cdot,S_t)$ (a non-adaptive design ignores them). The transcript starts with the control $[n]$ (observed for free) and then lists the $T$ chosen assortments with their exact choice probabilities. The design enables nest identification (Definition 2) if some decoder maps the transcript to the nest partition $\mathcal N$, correctly for every Nested Logit model on $[n]$ (with outside option) satisfying Assumption 1.
-- source:
--   Yu, Ma and Zhao, Experimental Assortments for Choice Estimation and Nest Identification, arXiv:2602.16137v2, Definition 2, p. 12; Theorem 11 and its proof, pp. 32–33

import Mathlib
import Definitions.hex_6d.hex_d7.Def_ExpAssortNest_NestedLogit
import Definitions.hex_37.hex_2f.Def_ExpAssortNest_Identifiability

namespace ExpAssortNest

/-!
# Adaptive experiment designs that enable nest identification (Definition 2, Section A.2)

Yu, Ma and Zhao, *Experimental Assortments for Choice Estimation and Nest Identification*,
arXiv:2602.16137v2, Definition 2 (p. 12) and the setting of Theorem 11 (p. 32).

Definition 2 (noiseless nest identification): the choice probabilities `φ(i, S)` are observed
for all `i ∈ S ∪ {0}` and all assortments `S` of the design (and the control `[n]`); the goal
is to recover the nest partition `𝒩`. In Theorem 11 a design `S = {S_t}_{t=1}^T` may be
adaptive: each `S_t ⊆ [n]` may depend on the observations of `S_1, …, S_{t−1}`; a non-adaptive
design is the case of constant choices. A design enables nest identification if the
observations determine `𝒩` for every Nested Logit model satisfying Assumption 1.

**Formalization Note.**
* An observation of an assortment `S` is the vector `x ↦ φ(x, S)` over `Option (Fin n)`
  (outside option `none`); a transcript is the list of (assortment, observation) pairs.
* A policy maps the transcript so far to the next assortment. The transcript starts with the
  control `[n]` (observed for free, not counted in `T`), followed by `T` adaptive rounds.
* `EnablesIdentification pol T`: some decoder maps the transcript to the set of nests,
  correctly for every `NestedLogit n` satisfying Assumption 1.
-/

/-- An observation: the choice probabilities `x ↦ φ(x, S)` of the offered assortment. -/
abbrev Observation (n : ℕ) := Option (Fin n) → ℝ

/-- An adaptive policy: the next assortment as a function of the transcript so far. -/
abbrev AdaptivePolicy (n : ℕ) := List (Finset (Fin n) × Observation n) → Finset (Fin n)

/-- The transcript after `t` adaptive rounds, for the choice function `φ S x`: the control
`[n]` first, then the assortments chosen by the policy with their observations. -/
def transcript {n : ℕ} (pol : AdaptivePolicy n) (φ : Finset (Fin n) → Observation n) :
    ℕ → List (Finset (Fin n) × Observation n)
  | 0 => [(Finset.univ, φ Finset.univ)]
  | t + 1 =>
      transcript pol φ t ++ [(pol (transcript pol φ t), φ (pol (transcript pol φ t)))]

/-- A design of `T` (adaptive) experiments enables nest identification: some decoder recovers
the nest partition from the transcript, for every Nested Logit model satisfying Assumption 1. -/
def EnablesIdentification {n : ℕ} (pol : AdaptivePolicy n) (T : ℕ) : Prop :=
  ∃ decode : List (Finset (Fin n) × Observation n) → Finset (Finset (Fin n)),
    ∀ M : NestedLogit n, M.Identifiable →
      decode (transcript pol (fun S x => M.phi x S) T) = M.P.parts

end ExpAssortNest


