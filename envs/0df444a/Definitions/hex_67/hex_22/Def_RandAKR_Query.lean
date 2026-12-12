-- Prove2me | Definitions.hex_67.hex_22.Def_RandAKR_Query
-- name    : RandAKR_Query
-- status  : Definition
-- author  : @Chengu Wang
-- created : 2026-12-12T08:17:16.232418+00:00
-- url     : https://prove2.me/theorems/6722af0d-b4de-5b27-9404-c3af5128546a
-- title:
--   Randomized query complexity $R_{1/3}(h)$ and $R_0(h)$ of a Boolean function on $2^\Omega$
-- statement:
--   Let $\Omega$ be a set of coordinates and identify a Boolean input with its set $X\subseteq\Omega$ of one-coordinates. For a Boolean function $h:2^\Omega\to\{0,1\}$ this file defines the two randomized query complexities used in the paper.
--
--   A randomized algorithm is a probability distribution over deterministic adaptive decision trees that query single coordinates.
--
--   1. $R_{1/3}(h)$ is the least $t$ for which some randomized algorithm makes at most $t$ queries on every input and every random choice, and satisfies
--   $$\Pr[\text{the algorithm errs on }X]\le\tfrac13\qquad\text{for every }X\subseteq\Omega.$$
--   2. $R_0(h)$ is the infimum, over randomized algorithms that are always correct, of the worst-case expected number of queries:
--   $$R_0(h)=\inf_{A\text{ zero-error}}\ \sup_{X\subseteq\Omega}\ \mathbb E[\#\text{queries of }A\text{ on }X].$$
--
--   The file also defines the probability that an algorithm queries a given coordinate on a given input, and the restriction $h_{\Lambda,\Gamma}(X)=h(\Gamma\cup X)$ for $X\subseteq\Lambda$, viewed as a Boolean function on the coordinate set $\Lambda$.
--
--   These are the standard worst-case-depth and expected-cost measures, and every later statement is phrased with them.
--
--   **Formalization Note** Decision trees and distributions over them are the published `QAlgorithms` definitions. $R_{1/3}$ is a natural number defined as an infimum of a set that is nonempty whenever $\Omega$ is finite, the only case used; $R_0$ is an extended nonnegative real.
-- source:
--   X. Sun, C. Wang, An Omega(n^(3/2)) Randomized Query Lower Bound for Monotone Graph Properties, arXiv:2612.06110v2, https://arxiv.org/abs/2612.06110v2, p. 1 (definitions of R_{1/3} and R_0), p. 3 Section 2 (graph and matrix notation; restrictions), p. 4 Lemma 5 (query probabilities)

import Mathlib
import Definitions.hex_ae.hex_fb.Def_QAlgorithms_Defs_Classical

/-!
# Randomized query complexity of Boolean functions on `2^Ω`

Source: X. Sun, C. Wang, arXiv:2612.06110v2, Section 1 (p. 1) and Section 2.
A Boolean input is identified with its set of one-coordinates, so a Boolean function is a map
`h : Set Ω → Bool`. Decision trees and their distributions are the published `QAlgorithms` ones.
-/

namespace RandAKR

open QAlgorithms
open scoped ENNReal

/-- The bit string of an input `X ⊆ Ω`: coordinate `e` is `1` exactly when `e ∈ X`. -/
noncomputable def bits {Ω : Type} (X : Set Ω) : Ω → Bool :=
  fun e => by classical exact decide (e ∈ X)

/-- `A` computes `h` with error at most `1/3` on every input, and every decision tree in its
support makes at most `t` queries on every input. -/
def ComputesWithin {Ω : Type} (A : RandDecisionTree Ω Bool Bool) (h : Set Ω → Bool) (t : ℕ) :
    Prop :=
  RandMakesAtMost A t ∧ ∀ X : Set Ω, 2 / 3 ≤ successProb A (bits X) (h X)

/-- `R_{1/3}(h)`: the minimum worst-case query cost of a randomized algorithm that errs with
probability at most `1/3` on each input. -/
noncomputable def R {Ω : Type} (h : Set Ω → Bool) : ℕ :=
  sInf {t : ℕ | ∃ A : RandDecisionTree Ω Bool Bool, ComputesWithin A h t}

/-- `A` is a zero-error algorithm for `h`: every tree in its support outputs `h X` on every `X`. -/
def IsZeroError {Ω : Type} (A : RandDecisionTree Ω Bool Bool) (h : Set Ω → Bool) : Prop :=
  ∀ t ∈ A.support, ∀ X : Set Ω, t.eval (bits X) = h X

/-- The expected number of queries that `A` makes on input `X`. -/
noncomputable def expectedQueries {Ω : Type} (A : RandDecisionTree Ω Bool Bool) (X : Set Ω) :
    ℝ≥0∞ :=
  ∑' t, A t * (t.queries (bits X) : ℝ≥0∞)

/-- `R₀(h)`: the minimum worst-case expected query cost of a zero-error randomized algorithm. -/
noncomputable def R0 {Ω : Type} (h : Set Ω → Bool) : ℝ≥0∞ :=
  ⨅ (A : RandDecisionTree Ω Bool Bool) (_ : IsZeroError A h), ⨆ X : Set Ω, expectedQueries A X

/-- The set of coordinates queried by a decision tree on the input `x`. -/
def queriedSet {Ω : Type} : DecisionTree Ω Bool Bool → (Ω → Bool) → Set Ω
  | .leaf _, _ => ∅
  | .node i next, x => insert i (queriedSet (next (x i)) x)

/-- The probability that `A` queries the coordinate `e` on input `X`. -/
noncomputable def queryProb {Ω : Type} (A : RandDecisionTree Ω Bool Bool) (X : Set Ω) (e : Ω) : ℝ :=
  (A.toOuterMeasure {t | e ∈ queriedSet t (bits X)}).toReal

/-- The restriction `h_{Λ,Γ}(X) = h(Γ ∪ X)`, `X ⊆ Λ`, with free coordinates `Λ` and fixed
background `Γ`, as a Boolean function on the coordinate set `Λ`. -/
def restrictFn {Ω : Type} (h : Set Ω → Bool) (Λ Γ : Set Ω) : Set Λ → Bool :=
  fun X => h (Γ ∪ Subtype.val '' X)

end RandAKR


