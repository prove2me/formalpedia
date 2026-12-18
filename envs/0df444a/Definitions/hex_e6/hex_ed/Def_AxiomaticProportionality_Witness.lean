-- Prove2me | Definitions.hex_e6.hex_ed.Def_AxiomaticProportionality_Witness
-- name    : AxiomaticProportionality_Witness
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:35:10.415266+00:00
-- url     : https://prove2.me/theorems/e6edfdef-4a67-5348-aeda-d930330b0ccd
-- title:
--   Local embeddings, witness functions and cohesiveness-based, individually discontent and merge-proof witnesses (Definitions 10–14)
-- statement:
--   **Definition 10.** For instances $\mathcal I,\hat{\mathcal I}$ with the same $k$, committees $W,\hat W$ and groups $N',\hat N'$, the pair $(N',W)$ **locally embeds** into $(\hat N',\hat W)$ if there are a bijection $\Phi_N:N'\to\hat N'$ and an injection $\Phi_C:W\cup\bigcup_{i\in N'}A_i\to\hat W\cup\bigcup_{i\in\hat N'}\hat A_i$ such that $\Phi_C(W)=\hat W$ and $c\in A_j\iff\Phi_C(c)\in\hat A_{\Phi_N(j)}$ for all $j\in N'$ and $c$ in the domain.
--
--   **Definition 11.** $w$ is a **witness function** of $f$ if $w(\mathcal I,W)\subseteq 2^N\setminus\{\emptyset\}$ and (i) $W\in f(\mathcal I)\iff w(\mathcal I,W)=\emptyset$, and (ii) witnesses transport along local embeddings into instances with $|\hat N|=|N|$. $f$ is **witness-based** if a witness function exists.
--
--   **Definitions 12–14.** For a witness function $w$ of $f$:
--   - $(f,w)$ is **cohesiveness-based** if every witness of a committee $W\notin f(\mathcal I)$ has $\bigcap_{i\in N'}(A_i\setminus W)\neq\emptyset$;
--   - it satisfies **individual discontentment** if a witness $N'$ stays a witness after every member of $N'$ takes the ballot of one $j\in N'$;
--   - it satisfies **merge-proofness** if a witness stays a witness under every profile $A'$ with $A'_i=A_i$ off $N'$ and $A_i\subseteq A'_i\subseteq\bigcup_{j\in N'}A_j$ on $N'$.
--
--   **Formalization Note.** The partial maps are total maps with `Set.BijOn`, `Set.InjOn` and `Set.MapsTo`. The predicates for Definitions 12–14 include "w is a witness function of f".
-- source:
--   Dong, Peters, An Axiomatic Analysis of Proportionality Notions in Approval-Based Multiwinner Voting, arXiv:2605.04612v1, Definitions 10–14, printed p. 13 (PDF p. 14); Definitions 10–11 printed p. 13, Definition 12 printed p. 14, Definition 13 printed p. 15, Definition 14 printed p. 17

import Mathlib
import Definitions.hex_ae.hex_e1.Def_AxiomaticProportionality_Instance

/-!
# Local embeddings, witness functions and axioms on witnesses (Dong–Peters)

arXiv:2605.04612v1, §4: Definition 10 (local embeddings), Definition 11 (witness functions and
witness-based notions), Definition 12 (cohesiveness-based), Definition 13 (individual
discontentment) and Definition 14 (merge-proofness), printed pp. 13–17, PDF pp. 14–18.
-/

namespace AxiomaticProportionality

/-- A **witness assignment**: for every instance `I` and set of candidates `W` a set
`w(I, W) ⊆ 2^N` of groups of voters. Only its values at committees `W ∈ (C choose k)` are used. -/
abbrev WitnessFn := (I : Instance) → Finset ℕ → Set (Finset (Fin I.n))

namespace Instance

variable (I : Instance)

/-- The candidates `W ∪ ⋃_{i ∈ N'} A_i` relevant to the pair `(N', W)`. -/
def relevant (W : Finset ℕ) (N' : Finset (Fin I.n)) : Finset ℕ := W ∪ N'.biUnion I.A

/-- **Definition 10** (printed p. 13, PDF p. 14). For instances `I = (N, A, C, k)` and
`I₂ = (N₂, A₂, C₂, k)` (the same `k`), committees `W ∈ (C choose k)` and `W₂ ∈ (C₂ choose k)` and
groups `N' ⊆ N`, `N₂' ⊆ N₂`: `(N', W)` **can be locally embedded** into `(N₂', W₂)` if there are a
bijection `Φ_N : N' → N₂'` and an injection `Φ_C : W ∪ ⋃_{N'} A_i → W₂ ∪ ⋃_{N₂'} A₂_i` with
`Φ_C(W) = W₂` and, for all `j ∈ N'` and `c ∈ W ∪ ⋃_{N'} A_i`, `c ∈ A_j ↔ Φ_C(c) ∈ A₂_{Φ_N(j)}`.
The partial maps are encoded as total maps with `Set.BijOn`, `Set.InjOn` and `Set.MapsTo` on the
relevant sets. -/
def LocallyEmbeds (I₂ : Instance) (N' : Finset (Fin I.n)) (W : Finset ℕ)
    (N₂ : Finset (Fin I₂.n)) (W₂ : Finset ℕ) : Prop :=
  I₂.k = I.k ∧ I.IsCommittee W ∧ I₂.IsCommittee W₂ ∧
    ∃ (φN : Fin I.n → Fin I₂.n) (φC : ℕ → ℕ),
      Set.BijOn φN (N' : Set (Fin I.n)) (N₂ : Set (Fin I₂.n)) ∧
      Set.InjOn φC (I.relevant W N' : Set ℕ) ∧
      Set.MapsTo φC (I.relevant W N' : Set ℕ) (I₂.relevant W₂ N₂ : Set ℕ) ∧
      W.image φC = W₂ ∧
      ∀ j ∈ N', ∀ c ∈ I.relevant W N', (c ∈ I.A j ↔ φC c ∈ I₂.A (φN j))

/-- The instance `I(j) = (N, A(j), C, k)` of Definition 13: every voter of `N'` takes the ballot
`A_j`, all other ballots are unchanged. -/
def copyBallot (N' : Finset (Fin I.n)) (j : Fin I.n) : Instance :=
  I.withProfile (fun i => if i ∈ N' then I.A j else I.A i)
    (fun i => by by_cases h : i ∈ N' <;> simp [h, I.A_subset])

end Instance

/-- **Definition 11** (printed p. 13, PDF p. 14). `w` is a **witness function** of `f` if for every
instance `I` and committee `W ∈ (C choose k)`, `w(I, W) ⊆ 2^N ∖ {∅}` and
(i) `W ∈ f(I)` if and only if `w(I, W) = ∅`;
(ii) if `N' ∈ w(I, W)` and `(N', W)` can be locally embedded into `(N₂', W₂)` in an instance
`I₂ = (N₂, A₂, C₂, k)` with `|N₂| = |N|`, then `N₂' ∈ w(I₂, W₂)`. -/
def IsWitnessFunction (f : ProportionalityNotion) (w : WitnessFn) : Prop :=
  (∀ (I : Instance) (W : Finset ℕ), I.IsCommittee W → ∅ ∉ w I W) ∧
  (∀ (I : Instance) (W : Finset ℕ), I.IsCommittee W → (W ∈ f I ↔ w I W = ∅)) ∧
  (∀ (I I₂ : Instance) (W W₂ : Finset ℕ) (N' : Finset (Fin I.n)) (N₂ : Finset (Fin I₂.n)),
    I₂.n = I.n → N' ∈ w I W → I.LocallyEmbeds I₂ N' W N₂ W₂ → N₂ ∈ w I₂ W₂)

/-- `f` is **witness-based** if it has a witness function (Definition 11). -/
def WitnessBased (f : ProportionalityNotion) : Prop := ∃ w : WitnessFn, IsWitnessFunction f w

/-- **Definition 12** (printed p. 14, PDF p. 15). For a witness function `w` of `f`, `(f, w)` is
**cohesiveness-based** if for every instance `I` and committee `W ∉ f(I)`,
`⋂_{i ∈ N'} (A_i ∖ W) ≠ ∅` for every `N' ∈ w(I, W)`. The definition presupposes that `w` is a
witness function of `f`, which is part of the predicate. -/
def CohesivenessBased (f : ProportionalityNotion) (w : WitnessFn) : Prop :=
  IsWitnessFunction f w ∧
    ∀ (I : Instance) (W : Finset ℕ), I.IsCommittee W → W ∉ f I →
      ∀ N' ∈ w I W, ∃ c : ℕ, ∀ i ∈ N', c ∈ I.A i \ W

/-- **Definition 13** (printed p. 15, PDF p. 16). For a witness function `w` of `f`, `(f, w)`
satisfies **individual discontentment** if for every instance `I`, committee `W`, witness
`N' ∈ w(I, W)` and voter `j ∈ N'`, `N' ∈ w(I(j), W)`, where in `I(j)` every voter of `N'` has the
ballot `A_j` and all other ballots are unchanged. -/
def IndividualDiscontentment (f : ProportionalityNotion) (w : WitnessFn) : Prop :=
  IsWitnessFunction f w ∧
    ∀ (I : Instance) (W : Finset ℕ), I.IsCommittee W → ∀ N' ∈ w I W, ∀ j ∈ N',
      N' ∈ w (I.copyBallot N' j) W

/-- **Definition 14** (printed p. 17, PDF p. 18). For a witness function `w` of `f`, `(f, w)`
satisfies **merge-proofness** if for every instance `I`, committee `W`, witness `N' ∈ w(I, W)` and
profile `A'` with `A'_i = A_i` for `i ∉ N'` and `A_i ⊆ A'_i ⊆ ⋃_{j ∈ N'} A_j` for `i ∈ N'`,
`N' ∈ w((N, A', C, k), W)`. -/
def MergeProofness (f : ProportionalityNotion) (w : WitnessFn) : Prop :=
  IsWitnessFunction f w ∧
    ∀ (I : Instance) (W : Finset ℕ), I.IsCommittee W → ∀ N' ∈ w I W,
      ∀ (A' : Fin I.n → Finset ℕ) (hA' : ∀ i, A' i ⊆ I.C),
        (∀ i, i ∉ N' → A' i = I.A i) → (∀ i ∈ N', I.A i ⊆ A' i ∧ A' i ⊆ N'.biUnion I.A) →
          N' ∈ w (I.withProfile A' hA') W

end AxiomaticProportionality


