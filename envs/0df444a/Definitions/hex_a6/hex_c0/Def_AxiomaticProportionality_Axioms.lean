-- Prove2me | Definitions.hex_a6.hex_c0.Def_AxiomaticProportionality_Axioms
-- name    : AxiomaticProportionality_Axioms
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:35:50.605529+00:00
-- url     : https://prove2.me/theorems/a6c014e5-783a-515c-a5fd-2366a7dce8b0
-- title:
--   Axioms on proportionality notions: Definitions 6–9, 16, 25–27 and the single-candidate conditions of Theorem 15
-- statement:
--   For a proportionality notion $f$:
--   - **independence of losers** (Def. 6): $W\in f(\mathcal I)$ and $c\in C\setminus W$ imply $W\in f(\mathcal I|_{C\setminus\{c\}})$;
--   - **robustness to fully satisfied voters** (Def. 7): $W\in f(\mathcal I)$ implies $W\in f(N,A',C,k)$ whenever every voter has $A'_i=A_i$ or $A'_i\subseteq A_i\cap W$;
--   - **monotonicity** (Def. 8): $W\in f(\mathcal I)$ implies $W\in f(N,A',C,k)$ for $A'\supseteq A$ with $A'_i\setminus A_i\subseteq W$;
--   - **independence of approval swaps** (Def. 9): the same for $A'$ with $A'_i\setminus W=A_i\setminus W$ and $|A'_i\cap W|=|A_i\cap W|$;
--   - **strong independence of losers** (Def. 16): independence of losers and $W\in f(\mathcal I|_{C'})\cap f(\mathcal I|_{C''})\Rightarrow W\in f(\mathcal I|_{C'\cup C''})$ for $C',C''\subseteq C$;
--   - **anonymity**, **neutrality** and **independence of unapproved candidates** (Defs. 25–27).
--
--   The printed single-candidate condition of Theorem 15 says that $W\in f(\mathcal I)$ iff $W\in f(\mathcal I|_{W\cup\{c\}})$ for all $c\in C\setminus W$. The corrected condition adds $W\in f(\mathcal I|_W)$ to the right-hand side.
--
--   **Formalization Note.** The printed $f(N,A,C',k)$ is read as $f(\mathcal I|_{C'})$. Neutrality uses maps $\sigma:\mathbb N\to\mathbb N$ that are injective on $C$.
-- source:
--   Dong, Peters, An Axiomatic Analysis of Proportionality Notions in Approval-Based Multiwinner Voting, arXiv:2605.04612v1, Definitions 6–9, printed p. 7 (PDF p. 8); Definitions 6–9 printed pp. 7–9, Definition 16 printed p. 24, Definitions 25–27 printed p. 33, Theorem 15 printed p. 24

import Mathlib
import Definitions.hex_ae.hex_e1.Def_AxiomaticProportionality_Instance

/-!
# Axioms on proportionality notions (Dong–Peters)

arXiv:2605.04612v1: independence of losers (Definition 6), robustness to fully satisfied voters
(Definition 7), monotonicity (Definition 8), independence of approval swaps (Definition 9), strong
independence of losers (Definition 16), anonymity (Definition 25), neutrality (Definition 26),
independence of unapproved candidates (Definition 27), and the two single-candidate conditions
compared in Theorem 15.
-/

namespace AxiomaticProportionality

/-- **Definition 6** (printed p. 7, PDF p. 8). `f` satisfies **independence of losers** if for every
instance `I`, every `W ∈ f(I)` and every `c ∈ C \ W`, `W ∈ f(I|C∖{c})`. (`|C ∖ {c}| ≥ k` holds
because `W ⊆ C ∖ {c}`; the proof of this bound is a quantified hypothesis.) -/
def IndependenceOfLosers (f : ProportionalityNotion) : Prop :=
  ∀ (I : Instance) (W : Finset ℕ), W ∈ f I → ∀ c ∈ I.C \ W,
    ∀ h : I.k ≤ (I.C.erase c).card, W ∈ f (I.restrict (I.C.erase c) h)

/-- **Definition 7** (printed p. 8, PDF p. 9). `f` satisfies **robustness to fully satisfied voters**
if for every instance `I`, every `W ∈ f(I)` and every profile `A'` such that for every voter either
`A'_i = A_i` or `A'_i ⊆ A_i ∩ W`, we have `W ∈ f(N, A', C, k)`. -/
def RobustnessToFullySatisfied (f : ProportionalityNotion) : Prop :=
  ∀ (I : Instance) (W : Finset ℕ), W ∈ f I →
    ∀ (A' : Fin I.n → Finset ℕ) (hA' : ∀ i, A' i ⊆ I.C),
      (∀ i, A' i = I.A i ∨ A' i ⊆ I.A i ∩ W) → W ∈ f (I.withProfile A' hA')

/-- **Definition 8** (printed p. 8, PDF p. 9). `f` satisfies **monotonicity** if for every instance
`I`, every `W ∈ f(I)` and every profile `A' ⊇ A` with `A'_i ∖ A_i ⊆ W` for all voters,
`W ∈ f(N, A', C, k)`. -/
def Monotonicity (f : ProportionalityNotion) : Prop :=
  ∀ (I : Instance) (W : Finset ℕ), W ∈ f I →
    ∀ (A' : Fin I.n → Finset ℕ) (hA' : ∀ i, A' i ⊆ I.C),
      (∀ i, I.A i ⊆ A' i ∧ A' i \ I.A i ⊆ W) → W ∈ f (I.withProfile A' hA')

/-- **Definition 9** (printed p. 9, PDF p. 10). `f` satisfies **independence of approval swaps** if
for every instance `I`, every `W ∈ f(I)` and every profile `A'` with `A'_i ∖ W = A_i ∖ W` and
`|A'_i ∩ W| = |A_i ∩ W|` for all voters, `W ∈ f(N, A', C, k)`. -/
def IndependenceOfApprovalSwaps (f : ProportionalityNotion) : Prop :=
  ∀ (I : Instance) (W : Finset ℕ), W ∈ f I →
    ∀ (A' : Fin I.n → Finset ℕ) (hA' : ∀ i, A' i ⊆ I.C),
      (∀ i, A' i \ W = I.A i \ W ∧ (A' i ∩ W).card = (I.A i ∩ W).card) →
        W ∈ f (I.withProfile A' hA')

/-- **Definition 16** (printed p. 24, PDF p. 25). `f` satisfies **strong independence of losers** if
it satisfies independence of losers and, for every instance `I` and candidate sets
`C', C'' ⊆ C` (each of size at least `k`), `W ∈ f(I|C') ∩ f(I|C'')` implies `W ∈ f(I|C' ∪ C'')`.
The printed `f(N, A, C', k)` is read as the restricted instance `f(I|C')`. -/
def StrongIndependenceOfLosers (f : ProportionalityNotion) : Prop :=
  IndependenceOfLosers f ∧
    ∀ (I : Instance) (W C' C'' : Finset ℕ), C' ⊆ I.C → C'' ⊆ I.C →
      ∀ (h' : I.k ≤ C'.card) (h'' : I.k ≤ C''.card) (h : I.k ≤ (C' ∪ C'').card),
        W ∈ f (I.restrict C' h') → W ∈ f (I.restrict C'' h'') → W ∈ f (I.restrict (C' ∪ C'') h)

/-- The single-candidate condition of **Theorem 15 as printed** (printed p. 24, PDF p. 25): for
every instance `I` and committee `W`, `W ∈ f(I)` if and only if there is no `c ∈ C ∖ W` with
`W ∉ f(I|W ∪ {c})`. -/
def PrintedSingleCandidateCondition (f : ProportionalityNotion) : Prop :=
  ∀ (I : Instance) (W : Finset ℕ), I.IsCommittee W →
    (W ∈ f I ↔ ∀ c ∈ I.C \ W, ∀ h : I.k ≤ (insert c W).card, W ∈ f (I.restrict (insert c W) h))

/-- The **corrected** single-candidate condition of Theorem 15: for every instance `I` and committee
`W`, `W ∈ f(I)` if and only if `W ∈ f(I|W)` and `W ∈ f(I|W ∪ {c})` for every `c ∈ C ∖ W`. It
differs from the printed condition only when `C = W` (where the printed right-hand side is
vacuously true). -/
def SingleCandidateCondition (f : ProportionalityNotion) : Prop :=
  ∀ (I : Instance) (W : Finset ℕ), I.IsCommittee W →
    (W ∈ f I ↔ (∀ h : I.k ≤ W.card, W ∈ f (I.restrict W h)) ∧
      ∀ c ∈ I.C \ W, ∀ h : I.k ≤ (insert c W).card, W ∈ f (I.restrict (insert c W) h))

/-- **Definition 25** (printed p. 33, PDF p. 34). `f` satisfies **anonymity** if for every instance
`I`, every bijection `π : N → N` and every committee `W ⊆ C`, `W ∈ f(N, A, C, k)` iff
`W ∈ f(N, A^π, C, k)` where `A^π_{π(i)} = A_i`. -/
def Anonymity (f : ProportionalityNotion) : Prop :=
  ∀ (I : Instance) (π : Equiv.Perm (Fin I.n)) (W : Finset ℕ), I.IsCommittee W →
    (W ∈ f I ↔ W ∈ f (I.permute π))

/-- **Definition 26** (printed p. 33, PDF p. 34). `f` satisfies **neutrality** if for every instance
`I`, every bijection `σ : C → Ĉ` and every committee `W ⊆ C`, `W ∈ f(N, A, C, k)` iff
`σ(W) ∈ f(N, σ(A), Ĉ, k)`. Bijections `C → Ĉ` onto finite sets `Ĉ ⊆ ℕ` are encoded as maps
`σ : ℕ → ℕ` injective on `C`, with `Ĉ = σ(C)`. -/
def Neutrality (f : ProportionalityNotion) : Prop :=
  ∀ (I : Instance) (σ : ℕ → ℕ) (hσ : Set.InjOn σ (I.C : Set ℕ)) (W : Finset ℕ), I.IsCommittee W →
    (W ∈ f I ↔ W.image σ ∈ f (I.rename σ hσ))

/-- **Definition 27** (printed p. 33, PDF p. 34). `f` satisfies **independence of unapproved
candidates** if for every instance `I`, every committee `W ⊆ C` and every `c ∈ C ∖ W` approved by no
voter, `W ∉ f(I)` implies `W ∉ f(I|C∖{c})`. -/
def IndependenceOfUnapprovedCandidates (f : ProportionalityNotion) : Prop :=
  ∀ (I : Instance) (W : Finset ℕ), I.IsCommittee W → ∀ c ∈ I.C \ W, (∀ i, c ∉ I.A i) →
    ∀ h : I.k ≤ (I.C.erase c).card, W ∉ f I → W ∉ f (I.restrict (I.C.erase c) h)

end AxiomaticProportionality


