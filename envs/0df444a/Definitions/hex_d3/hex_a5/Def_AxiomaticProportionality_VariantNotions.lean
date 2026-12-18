-- Prove2me | Definitions.hex_d3.hex_a5.Def_AxiomaticProportionality_VariantNotions
-- name    : AxiomaticProportionality_VariantNotions
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:37:53.828679+00:00
-- url     : https://prove2.me/theorems/d3a5b053-591a-5c9f-8cdf-addb008bc8a2
-- title:
--   NPR, EJR+ ∩ exPareto, Droop-, equal-, weak- and difference-EJR+, overlap-PJR, weak- and difference-PJR+ and their natural witnesses
-- statement:
--   - **NPR** (Def. 17): $W$ is $g_\varepsilon$-representative for some $\varepsilon>0$, i.e. every $\ell$-large $N'\subseteq N_c$ ($c\notin W$) has average $|A_i\cap W|$ at least $\ell-1+\varepsilon$.
--   - **External Pareto optimality**: there is no set $W'$ of at most $k$ candidates, disjoint from $W$, with $|A_i\cap W|<|A_i\cap W'|$ for every voter. $\mathrm{EJR+}\cap\mathrm{exPareto}$ is the intersection.
--   - **Droop-EJR+** (Def. 18): EJR+ with $|N'|>\ell n/(k+1)$.
--   - **equal-EJR+** (Def. 19): EJR+ restricted to groups whose members have equal $|A_i\cap W|$.
--   - **weak-EJR+** and **weak-PJR+** (Defs. 20, 23): only the whole supports $N_c$ may deviate.
--   - **difference-EJR+** and **difference-PJR+** (Defs. 21, 24): only groups with equal $A_i\setminus W$ may deviate, with the EJR-style and the PJR-style count respectively.
--   - **overlap-PJR** (Def. 22): only $\ell$-cohesive, $\ell$-large groups with equal $A_i\cap W$ and $|A_i\cap W|<\ell$ may deviate.
--
--   Natural witnesses are the forbidden groups. NPR's natural witness consists of the $\ell$-large $N'\subseteq N_c$ with average $|A_i\cap W|\le\ell-1$. The natural witness of $\mathrm{EJR+}\cap\mathrm{exPareto}$ consists of the EJR+ witnesses, together with $N$ when $W$ is not externally Pareto optimal.
--
--   **Corrections.** Definition 21 is printed with the PJR-style count, which makes it identical to Definition 24. It is corrected to the EJR-style count. External Pareto optimality is printed over committees ($|W'|=k$) and is corrected to $|W'|\le k$. DISPROOF.md gives both counterexamples.
-- source:
--   Dong, Peters, An Axiomatic Analysis of Proportionality Notions in Approval-Based Multiwinner Voting, arXiv:2605.04612v1, Appendices C–D, Definitions 17–24, printed p. 24 (PDF p. 25); Definition 17 printed p. 24, exPareto printed p. 26, Definitions 18–24 printed pp. 27–32

import Mathlib
import Definitions.hex_a2.hex_d5.Def_AxiomaticProportionality_NaturalWitnesses

/-!
# Variant notions of Appendices C and D and their natural witnesses (Dong–Peters)

arXiv:2605.04612v1: near perfect representation NPR (Definition 17, printed p. 24, PDF p. 25),
external Pareto optimality and `EJR+ ∩ exPareto` (printed p. 26, PDF p. 27), Droop-EJR+
(Definition 18), equal-EJR+ (Definition 19), weak-EJR+ (Definition 20), difference-EJR+
(Definition 21, corrected), overlap-PJR (Definition 22), weak-PJR+ (Definition 23) and
difference-PJR+ (Definition 24), printed pp. 27–32, PDF pp. 28–33.
-/

namespace AxiomaticProportionality

namespace Instance

variable (I : Instance)

/-- **NPR** (Definition 17 with `g_ε(ℓ) = ℓ − 1 + ε`, printed p. 24, PDF p. 25): `W` is
`g_ε`-representative for some `ε > 0`, i.e. there is `ε > 0` such that for every `ℓ ∈ [k]`, every
`c ∈ C ∖ W` and every group `N' ⊆ N_c` with `|N'| ≥ ℓ n / k`,
`(1/|N'|) ∑_{i ∈ N'} |A_i ∩ W| ≥ ℓ − 1 + ε`. The `ε` is chosen once per committee. -/
def NPRCond (W : Finset ℕ) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ ℓ : ℕ, 1 ≤ ℓ → ℓ ≤ I.k → ∀ c ∈ I.C \ W, ∀ N' ⊆ I.supporters c,
    I.IsLarge ℓ N' →
      (ℓ : ℝ) - 1 + ε ≤ (∑ i ∈ N', ((I.A i ∩ W).card : ℝ)) / (N'.card : ℝ)

/-- **External Pareto optimality** (printed p. 26, PDF p. 27, **corrected**): there is no set
`W' ⊆ C` of at most `k` candidates with `W ∩ W' = ∅` and `|A_i ∩ W| < |A_i ∩ W'|` for every voter
`i ∈ N`. The printed text quantifies over committees `W'` (exactly `k` candidates); with that
reading `EJR+ ∩ exPareto` violates independence of unapproved candidates, hence is not
witness-based (Proposition 29), contradicting Proposition 18. -/
def ExPareto (W : Finset ℕ) : Prop :=
  ¬∃ W' : Finset ℕ, W' ⊆ I.C ∧ W'.card ≤ I.k ∧ Disjoint W W' ∧
    ∀ i : Fin I.n, (I.A i ∩ W).card < (I.A i ∩ W').card

/-- **Droop-EJR+** (Definition 18, printed p. 27, PDF p. 28): for every `ℓ ∈ [k]`, `c ∈ C ∖ W` and
group `N' ⊆ N_c` with `|N'| > ℓ n / (k + 1)`, some `i ∈ N'` has `|A_i ∩ W| ≥ ℓ`. -/
def DroopEJRPlusCond (W : Finset ℕ) : Prop :=
  ∀ ℓ : ℕ, 1 ≤ ℓ → ℓ ≤ I.k → ∀ c ∈ I.C \ W, ∀ N' ⊆ I.supporters c,
    ℓ * I.n < (I.k + 1) * N'.card → ∃ i ∈ N', ℓ ≤ (I.A i ∩ W).card

/-- **equal-EJR+** (Definition 19, printed p. 28, PDF p. 29): for every `ℓ ∈ [k]`, `c ∈ C ∖ W` and
`ℓ`-large group `N' ⊆ N_c` with `|A_i ∩ W| = |A_j ∩ W|` for all `i, j ∈ N'`,
`|A_i ∩ W| ≥ ℓ` for all `i ∈ N'`. -/
def EqualEJRPlusCond (W : Finset ℕ) : Prop :=
  ∀ ℓ : ℕ, 1 ≤ ℓ → ℓ ≤ I.k → ∀ c ∈ I.C \ W, ∀ N' ⊆ I.supporters c, I.IsLarge ℓ N' →
    (∀ i ∈ N', ∀ j ∈ N', (I.A i ∩ W).card = (I.A j ∩ W).card) →
      ∀ i ∈ N', ℓ ≤ (I.A i ∩ W).card

/-- **weak-EJR+** (Definition 20, printed p. 29, PDF p. 30): there is no `c ∈ C ∖ W` and `ℓ ∈ [k]`
with `|N_c| ≥ ℓ n / k` and `|A_i ∩ W| < ℓ` for all `i ∈ N_c`. -/
def WeakEJRPlusCond (W : Finset ℕ) : Prop :=
  ¬∃ c ∈ I.C \ W, ∃ ℓ : ℕ, 1 ≤ ℓ ∧ ℓ ≤ I.k ∧ I.IsLarge ℓ (I.supporters c) ∧
    ∀ i ∈ I.supporters c, (I.A i ∩ W).card < ℓ

/-- **difference-EJR+** (Definition 21, printed p. 29, PDF p. 30, **corrected**): there is no
`c ∈ C ∖ W`, `ℓ ∈ [k]` and group `N' ⊆ N_c` with `|N'| ≥ ℓ n / k`, `A_i ∖ W = A_j ∖ W` for all
`i, j ∈ N'`, and `|A_i ∩ W| < ℓ` for all `i ∈ N'`. The printed definition uses the PJR-style
count `|⋃_{i ∈ N'} (A_i ∩ W)| < ℓ` (identical to Definition 24); with it the
independence-of-approval-swaps clause of Proposition 23 is false. -/
def DifferenceEJRPlusCond (W : Finset ℕ) : Prop :=
  ¬∃ c ∈ I.C \ W, ∃ ℓ : ℕ, 1 ≤ ℓ ∧ ℓ ≤ I.k ∧ ∃ N' ⊆ I.supporters c, I.IsLarge ℓ N' ∧
    (∀ i ∈ N', ∀ j ∈ N', I.A i \ W = I.A j \ W) ∧ ∀ i ∈ N', (I.A i ∩ W).card < ℓ

/-- **overlap-PJR** (Definition 22, printed p. 30, PDF p. 31): there is no `ℓ ∈ [k]` and
`ℓ`-cohesive group `N'` with `|N'| ≥ ℓ n / k`, `A_i ∩ W = A_j ∩ W` for all `i, j ∈ N'` and
`|A_i ∩ W| < ℓ` for the voters `i ∈ N'` (all of which have the same `A_i ∩ W`). -/
def OverlapPJRCond (W : Finset ℕ) : Prop :=
  ¬∃ ℓ : ℕ, 1 ≤ ℓ ∧ ℓ ≤ I.k ∧ ∃ N' : Finset (Fin I.n), I.IsCohesive ℓ N' ∧ I.IsLarge ℓ N' ∧
    (∀ i ∈ N', ∀ j ∈ N', I.A i ∩ W = I.A j ∩ W) ∧ ∀ i ∈ N', (I.A i ∩ W).card < ℓ

/-- **weak-PJR+** (Definition 23, printed p. 31, PDF p. 32): there is no `c ∈ C ∖ W` and `ℓ ∈ [k]`
with `|N_c| ≥ ℓ n / k` and `|⋃_{i ∈ N_c} (A_i ∩ W)| < ℓ`. -/
def WeakPJRPlusCond (W : Finset ℕ) : Prop :=
  ¬∃ c ∈ I.C \ W, ∃ ℓ : ℕ, 1 ≤ ℓ ∧ ℓ ≤ I.k ∧ I.IsLarge ℓ (I.supporters c) ∧
    (I.groupWinners W (I.supporters c)).card < ℓ

/-- **difference-PJR+** (Definition 24, printed p. 32, PDF p. 33): there is no `c ∈ C ∖ W`,
`ℓ ∈ [k]` and group `N' ⊆ N_c` with `|N'| ≥ ℓ n / k`, `A_i ∖ W = A_j ∖ W` for all `i, j ∈ N'` and
`|⋃_{i ∈ N'} (A_i ∩ W)| < ℓ`. -/
def DifferencePJRPlusCond (W : Finset ℕ) : Prop :=
  ¬∃ c ∈ I.C \ W, ∃ ℓ : ℕ, 1 ≤ ℓ ∧ ℓ ≤ I.k ∧ ∃ N' ⊆ I.supporters c, I.IsLarge ℓ N' ∧
    (∀ i ∈ N', ∀ j ∈ N', I.A i \ W = I.A j \ W) ∧ (I.groupWinners W N').card < ℓ

end Instance

/-- The proportionality notion `NPR` (Definition 17). -/
def NPR : ProportionalityNotion := ProportionalityNotion.ofPred fun I W => I.NPRCond W

/-- The proportionality notion `EJR+ ∩ exPareto`: `EJR+(I) ∩ exPareto(I)` (printed p. 26, PDF
p. 27). -/
def EJRPlusExPareto : ProportionalityNotion :=
  ProportionalityNotion.ofPred fun I W => I.EJRPlusCond W ∧ I.ExPareto W

/-- The proportionality notion `Droop-EJR+` (Definition 18). -/
def DroopEJRPlus : ProportionalityNotion := ProportionalityNotion.ofPred fun I W => I.DroopEJRPlusCond W

/-- The proportionality notion `equal-EJR+` (Definition 19). -/
def EqualEJRPlus : ProportionalityNotion := ProportionalityNotion.ofPred fun I W => I.EqualEJRPlusCond W

/-- The proportionality notion `weak-EJR+` (Definition 20). -/
def WeakEJRPlus : ProportionalityNotion := ProportionalityNotion.ofPred fun I W => I.WeakEJRPlusCond W

/-- The proportionality notion `difference-EJR+` (Definition 21, corrected count). -/
def DifferenceEJRPlus : ProportionalityNotion :=
  ProportionalityNotion.ofPred fun I W => I.DifferenceEJRPlusCond W

/-- The proportionality notion `overlap-PJR` (Definition 22). -/
def OverlapPJR : ProportionalityNotion := ProportionalityNotion.ofPred fun I W => I.OverlapPJRCond W

/-- The proportionality notion `weak-PJR+` (Definition 23). -/
def WeakPJRPlus : ProportionalityNotion := ProportionalityNotion.ofPred fun I W => I.WeakPJRPlusCond W

/-- The proportionality notion `difference-PJR+` (Definition 24). -/
def DifferencePJRPlus : ProportionalityNotion :=
  ProportionalityNotion.ofPred fun I W => I.DifferencePJRPlusCond W

/-- **Natural witness of NPR** (not printed; the reading recorded for Propositions 17 and 19): the
groups `N' ⊆ N_c` (`c ∈ C ∖ W`) that are `ℓ`-large for some `ℓ ∈ [k]` with average satisfaction
`(1/|N'|) ∑_{i ∈ N'} |A_i ∩ W| ≤ ℓ − 1`, written `∑_{i ∈ N'} |A_i ∩ W| + |N'| ≤ ℓ |N'|`. -/
def wNPR : WitnessFn := fun I W =>
  {N' | ∃ ℓ : ℕ, 1 ≤ ℓ ∧ ℓ ≤ I.k ∧ ∃ c ∈ I.C \ W, N' ⊆ I.supporters c ∧ I.IsLarge ℓ N' ∧
    (∑ i ∈ N', (I.A i ∩ W).card) + N'.card ≤ ℓ * N'.card}

/-- **Natural witness of `EJR+ ∩ exPareto`** (printed p. 26, PDF p. 27): every EJR+ natural witness,
together with the whole electorate `N` when `W` is not externally Pareto optimal. -/
def wEJRPlusExPareto : WitnessFn := fun I W =>
  wEJRPlus I W ∪ {N' | N' = Finset.univ ∧ ¬ I.ExPareto W}

/-- **Natural witness of Droop-EJR+**: the groups that Definition 18 forbids. -/
def wDroopEJRPlus : WitnessFn := fun I W =>
  {N' | ∃ ℓ : ℕ, 1 ≤ ℓ ∧ ℓ ≤ I.k ∧ ∃ c ∈ I.C \ W, N' ⊆ I.supporters c ∧
    ℓ * I.n < (I.k + 1) * N'.card ∧ ∀ i ∈ N', (I.A i ∩ W).card < ℓ}

/-- **Natural witness of equal-EJR+**: the groups that Definition 19 forbids. -/
def wEqualEJRPlus : WitnessFn := fun I W =>
  {N' | ∃ ℓ : ℕ, 1 ≤ ℓ ∧ ℓ ≤ I.k ∧ ∃ c ∈ I.C \ W, N' ⊆ I.supporters c ∧ I.IsLarge ℓ N' ∧
    (∀ i ∈ N', ∀ j ∈ N', (I.A i ∩ W).card = (I.A j ∩ W).card) ∧
    ∃ i ∈ N', (I.A i ∩ W).card < ℓ}

/-- **Natural witness of overlap-PJR**: the groups that Definition 22 forbids. -/
def wOverlapPJR : WitnessFn := fun I W =>
  {N' | ∃ ℓ : ℕ, 1 ≤ ℓ ∧ ℓ ≤ I.k ∧ I.IsCohesive ℓ N' ∧ I.IsLarge ℓ N' ∧
    (∀ i ∈ N', ∀ j ∈ N', I.A i ∩ W = I.A j ∩ W) ∧ ∀ i ∈ N', (I.A i ∩ W).card < ℓ}

end AxiomaticProportionality


