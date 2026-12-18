-- Prove2me | Definitions.hex_ca.hex_19.Def_AxiomaticProportionality_FullNotions
-- name    : AxiomaticProportionality_FullNotions
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:37:55.858311+00:00
-- url     : https://prove2.me/theorems/ca19d2da-9aff-537e-8780-ea28dc52bdbb
-- title:
--   FJR, FPJR, the sub-core (Definitions 15, 30) and priceability (Definition 31)
-- statement:
--   For $T\subseteq C$ and $\beta\in[k]$, a group $N'$ is **$(\beta,T)$-cohesive** if $|A_i\cap T|\ge\beta$ for all $i\in N'$ and $|N'|\ge|T|n/k$.
--   - **FJR** (Def. 28): every non-empty $(\beta,T)$-cohesive group contains a voter with $|A_i\cap W|\ge\beta$.
--   - **FPJR** (Def. 29): every non-empty $(\beta,T)$-cohesive group has $|\bigcup_{i\in N'}(A_i\cap W)|\ge\beta$.
--   - **Sub-core** (Def. 30): there is no $\ell\in[k]$, $\ell$-large $N'$ and $C'\subseteq C$ with $|C'|\le\ell$ and $A_i\cap C'\supsetneq A_i\cap W$ for all $i\in N'$. Definition 15 is its equivalent form over $C'\subseteq C\setminus W$, with the bound $|\bigcup_{i\in N'}(A_i\cap W)|>\ell-|C'|$.
--   - **Priceability** (Def. 31): there are a budget $B>0$ and prices $p:N\times C\to[0,1]$ satisfying C1–C5.
--
--   The natural witnesses of FJR, FPJR and the sub-core are the forbidden groups.
-- source:
--   Dong, Peters, An Axiomatic Analysis of Proportionality Notions in Approval-Based Multiwinner Voting, arXiv:2605.04612v1, Appendix F, Definitions 28–31, printed p. 39 (PDF p. 40); Definitions 28–29 printed p. 40, Definition 30 printed p. 41, Definition 15 printed p. 18, Definition 31 printed p. 42

import Mathlib
import Definitions.hex_a2.hex_d5.Def_AxiomaticProportionality_NaturalWitnesses

/-!
# FJR, FPJR, the sub-core and priceability (Dong–Peters)

arXiv:2605.04612v1, Appendix F: `(β, T)`-cohesive groups and FJR (Definition 28, printed pp. 39–40,
PDF pp. 40–41), FPJR (Definition 29, printed p. 40, PDF p. 41), the sub-core (Definition 30,
printed p. 41, PDF p. 42, and its equivalent form Definition 15, printed p. 18, PDF p. 19) and
priceability (Definition 31, printed p. 42, PDF p. 43), with the natural witnesses of FJR, FPJR and
the sub-core.
-/

namespace AxiomaticProportionality

namespace Instance

variable (I : Instance)

/-- For `T ⊆ C` and `β ∈ [k]`, a group `N'` is **`(β, T)`-cohesive** (printed p. 40, PDF p. 41) if
`|A_i ∩ T| ≥ β` for all `i ∈ N'` and `|N'| ≥ |T| n / k`. -/
def IsBetaTCohesive (β : ℕ) (T : Finset ℕ) (N' : Finset (Fin I.n)) : Prop :=
  T ⊆ I.C ∧ (∀ i ∈ N', β ≤ (I.A i ∩ T).card) ∧ T.card * I.n ≤ I.k * N'.card

/-- **FJR** (Definition 28): for every `β ∈ [k]`, `T ⊆ C` and every non-empty `(β, T)`-cohesive
group `N'`, some `i ∈ N'` has `|A_i ∩ W| ≥ β`. (Deviating groups are non-empty: the empty group is
`(β, ∅)`-cohesive.) -/
def FJRCond (W : Finset ℕ) : Prop :=
  ∀ β : ℕ, 1 ≤ β → β ≤ I.k → ∀ (T : Finset ℕ) (N' : Finset (Fin I.n)), N'.Nonempty →
    I.IsBetaTCohesive β T N' → ∃ i ∈ N', β ≤ (I.A i ∩ W).card

/-- **FPJR** (Definition 29): for every `β ∈ [k]`, `T ⊆ C` and every non-empty `(β, T)`-cohesive
group `N'`, `|⋃_{i ∈ N'} (A_i ∩ W)| ≥ β`. -/
def FPJRCond (W : Finset ℕ) : Prop :=
  ∀ β : ℕ, 1 ≤ β → β ≤ I.k → ∀ (T : Finset ℕ) (N' : Finset (Fin I.n)), N'.Nonempty →
    I.IsBetaTCohesive β T N' → β ≤ (I.groupWinners W N').card

/-- **Sub-core** (Definition 30): there is no `ℓ ∈ [k]`, group `N'` with `|N'| ≥ ℓ n / k` and set
`C' ⊆ C` with `|C'| ≤ ℓ` such that `A_i ∩ C' ⊋ A_i ∩ W` (strict superset) for all `i ∈ N'`. -/
def SubCoreCond (W : Finset ℕ) : Prop :=
  ¬∃ ℓ : ℕ, 1 ≤ ℓ ∧ ℓ ≤ I.k ∧ ∃ (N' : Finset (Fin I.n)) (C' : Finset ℕ), C' ⊆ I.C ∧
    I.IsLarge ℓ N' ∧ C'.card ≤ ℓ ∧ ∀ i ∈ N', I.A i ∩ W ⊂ I.A i ∩ C'

/-- **Definition 15** (printed p. 18, PDF p. 19), the equivalent form of the sub-core: for every
`C' ⊆ C ∖ W`, `ℓ ∈ [k]` and `N' ⊆ {i ∈ N : A_i ∩ C' ≠ ∅}` with `|N'| ≥ ℓ n / k`,
`|⋃_{i ∈ N'} (A_i ∩ W)| > ℓ − |C'|` (written `ℓ < |⋃_{i ∈ N'} (A_i ∩ W)| + |C'|`). -/
def SubCoreDef15Cond (W : Finset ℕ) : Prop :=
  ∀ C' ⊆ I.C \ W, ∀ ℓ : ℕ, 1 ≤ ℓ → ℓ ≤ I.k →
    ∀ N' ⊆ Finset.univ.filter (fun i => (I.A i ∩ C').Nonempty),
      I.IsLarge ℓ N' → ℓ < (I.groupWinners W N').card + C'.card

/-- **Priceability** (Definition 31, printed p. 42, PDF p. 43): there are a budget `B > 0` and a
price system `p : N × C → [0, 1]` with
(C1) `c ∉ A_i ⇒ p(i, c) = 0`; (C2) `∑_{c ∈ C} p(i, c) ≤ B / n` for all `i`;
(C3) `∑_{i ∈ N} p(i, c) = 1` for all `c ∈ W`; (C4) `∑_{i ∈ N} p(i, c) = 0` for all `c ∉ W`;
(C5) `∑_{i ∈ N_c} (B / n − ∑_{c' ∈ A_i} p(i, c')) ≤ 1` for all `c ∉ W` (`c ∈ C`). -/
def PriceableCond (W : Finset ℕ) : Prop :=
  ∃ (B : ℝ) (p : Fin I.n → ℕ → ℝ), 0 < B ∧
    (∀ i, ∀ c ∈ I.C, 0 ≤ p i c ∧ p i c ≤ 1) ∧
    (∀ i, ∀ c ∈ I.C, c ∉ I.A i → p i c = 0) ∧
    (∀ i, ∑ c ∈ I.C, p i c ≤ B / I.n) ∧
    (∀ c ∈ W, ∑ i, p i c = 1) ∧
    (∀ c ∈ I.C \ W, ∑ i, p i c = 0) ∧
    (∀ c ∈ I.C \ W, ∑ i ∈ I.supporters c, (B / I.n - ∑ c' ∈ I.A i, p i c') ≤ 1)

end Instance

/-- The proportionality notion `FJR` (Definition 28). -/
def FJR : ProportionalityNotion := ProportionalityNotion.ofPred fun I W => I.FJRCond W

/-- The proportionality notion `FPJR` (Definition 29). -/
def FPJR : ProportionalityNotion := ProportionalityNotion.ofPred fun I W => I.FPJRCond W

/-- The proportionality notion `sub-core` (Definition 30). -/
def SubCore : ProportionalityNotion := ProportionalityNotion.ofPred fun I W => I.SubCoreCond W

/-- The proportionality notion `priceability` (Definition 31). -/
def Priceability : ProportionalityNotion := ProportionalityNotion.ofPred fun I W => I.PriceableCond W

/-- **Natural witness of FJR**: the non-empty `(β, T)`-cohesive groups (`β ∈ [k]`) with
`|A_i ∩ W| < β` for all members. -/
def wFJR : WitnessFn := fun I W =>
  {N' | N'.Nonempty ∧ ∃ β : ℕ, 1 ≤ β ∧ β ≤ I.k ∧ ∃ T : Finset ℕ, I.IsBetaTCohesive β T N' ∧
    ∀ i ∈ N', (I.A i ∩ W).card < β}

/-- **Natural witness of FPJR**: the non-empty `(β, T)`-cohesive groups (`β ∈ [k]`) with
`|⋃_{i ∈ N'} (A_i ∩ W)| < β`. -/
def wFPJR : WitnessFn := fun I W =>
  {N' | N'.Nonempty ∧ ∃ β : ℕ, 1 ≤ β ∧ β ≤ I.k ∧ ∃ T : Finset ℕ, I.IsBetaTCohesive β T N' ∧
    (I.groupWinners W N').card < β}

/-- **Natural witness of the sub-core**: the groups `N'` that deviate in the sense of Definition 30
(by the proof of Proposition 36 these are exactly the groups violating Definition 15). -/
def wSubCore : WitnessFn := fun I W =>
  {N' | ∃ ℓ : ℕ, 1 ≤ ℓ ∧ ℓ ≤ I.k ∧ ∃ C' : Finset ℕ, C' ⊆ I.C ∧ I.IsLarge ℓ N' ∧ C'.card ≤ ℓ ∧
    ∀ i ∈ N', I.A i ∩ W ⊂ I.A i ∩ C'}

end AxiomaticProportionality


