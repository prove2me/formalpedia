-- Prove2me | Definitions.hex_de.hex_f9.Def_AxiomaticProportionality_JRNotions
-- name    : AxiomaticProportionality_JRNotions
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:35:31.098361+00:00
-- url     : https://prove2.me/theorems/def92468-2e39-59b8-bfab-1d0fb5a7a5ae
-- title:
--   PJR, EJR, PJR+, EJR+, JR and core stability (Definitions 1–3)
-- statement:
--   A committee $W$ satisfies
--   - **PJR** if every $\ell$-large, $\ell$-cohesive group $N'$ ($\ell\in[k]$) has $|\bigcup_{i\in N'}(A_i\cap W)|\ge\ell$;
--   - **EJR** if every such group contains a voter with $|A_i\cap W|\ge\ell$;
--   - **PJR+** if for every $\ell\in[k]$, $c\notin W$ and $\ell$-large $N'\subseteq N_c$, $|\bigcup_{i\in N'}(A_i\cap W)|\ge\ell$;
--   - **EJR+** if for every $\ell\in[k]$, $c\notin W$ and $\ell$-large $N'\subseteq N_c$, some $i\in N'$ has $|A_i\cap W|\ge\ell$;
--   - **JR** (the case $\ell=1$) if every group with $|N'|\ge n/k$ and $\bigcap_{i\in N'}A_i\neq\emptyset$ contains a voter with $A_i\cap W\ne\emptyset$;
--   - **core stability** if there is no non-empty $N'$ and $T\subseteq C$ with $|N'|\ge|T|n/k$ and $|A_i\cap T|>|A_i\cap W|$ for all $i\in N'$.
--
--   Each defines a proportionality notion: the committees in $\binom Ck$ that satisfy it.
--
--   **Formalization Note.** The core's deviating group is required to be non-empty, since $N'=T=\emptyset$ would otherwise deviate.
-- source:
--   Dong, Peters, An Axiomatic Analysis of Proportionality Notions in Approval-Based Multiwinner Voting, arXiv:2605.04612v1, Definitions 1–3, printed p. 5 (PDF p. 6); core stability printed p. 4 and in the proof of Proposition 1 (printed p. 21); JR in Proposition 30 (printed p. 35)

import Mathlib
import Definitions.hex_ae.hex_e1.Def_AxiomaticProportionality_Instance

/-!
# PJR, EJR, PJR+, EJR+, JR and core stability (Dong–Peters)

arXiv:2605.04612v1, Definitions 1–3 (printed p. 5, PDF p. 6), justified representation (the
`ℓ = 1` case, used in Proposition 30, printed p. 34, PDF p. 35) and core stability (printed p. 4,
PDF p. 5; Proposition 1's proof, printed p. 21, PDF p. 22). Each notion is the proportionality
notion selecting the committees that satisfy the condition. `ℓ` ranges over `[k] = {1, …, k}`.
-/

namespace AxiomaticProportionality

namespace Instance

variable (I : Instance)

/-- **PJR** (Definition 2): for every `ℓ ∈ [k]` and every `ℓ`-large and `ℓ`-cohesive group `N'`,
`|⋃_{i ∈ N'} (A_i ∩ W)| ≥ ℓ`. -/
def PJRCond (W : Finset ℕ) : Prop :=
  ∀ ℓ : ℕ, 1 ≤ ℓ → ℓ ≤ I.k → ∀ N' : Finset (Fin I.n),
    I.IsLarge ℓ N' → I.IsCohesive ℓ N' → ℓ ≤ (I.groupWinners W N').card

/-- **EJR** (Definition 2): for every `ℓ ∈ [k]` and every `ℓ`-large and `ℓ`-cohesive group `N'`,
some `i ∈ N'` has `|A_i ∩ W| ≥ ℓ`. -/
def EJRCond (W : Finset ℕ) : Prop :=
  ∀ ℓ : ℕ, 1 ≤ ℓ → ℓ ≤ I.k → ∀ N' : Finset (Fin I.n),
    I.IsLarge ℓ N' → I.IsCohesive ℓ N' → ∃ i ∈ N', ℓ ≤ (I.A i ∩ W).card

/-- **PJR+** (Definition 3): for every `ℓ ∈ [k]`, every `c ∈ C ∖ W` and every `ℓ`-large group
`N' ⊆ N_c`, `|⋃_{i ∈ N'} (A_i ∩ W)| ≥ ℓ`. -/
def PJRPlusCond (W : Finset ℕ) : Prop :=
  ∀ ℓ : ℕ, 1 ≤ ℓ → ℓ ≤ I.k → ∀ c ∈ I.C \ W, ∀ N' ⊆ I.supporters c,
    I.IsLarge ℓ N' → ℓ ≤ (I.groupWinners W N').card

/-- **EJR+** (Definition 3): for every `ℓ ∈ [k]`, every `c ∈ C ∖ W` and every `ℓ`-large group
`N' ⊆ N_c`, some `i ∈ N'` has `|A_i ∩ W| ≥ ℓ`. -/
def EJRPlusCond (W : Finset ℕ) : Prop :=
  ∀ ℓ : ℕ, 1 ≤ ℓ → ℓ ≤ I.k → ∀ c ∈ I.C \ W, ∀ N' ⊆ I.supporters c,
    I.IsLarge ℓ N' → ∃ i ∈ N', ℓ ≤ (I.A i ∩ W).card

/-- **JR** (justified representation, the `ℓ = 1` case of PJR/EJR): every `1`-large, `1`-cohesive
group `N'` (`|N'| ≥ n/k`, `⋂_{i ∈ N'} A_i ≠ ∅`) contains a voter with `A_i ∩ W ≠ ∅`. -/
def JRCond (W : Finset ℕ) : Prop :=
  ∀ N' : Finset (Fin I.n), I.IsLarge 1 N' → I.IsCohesive 1 N' → ∃ i ∈ N', (I.A i ∩ W).Nonempty

/-- **Core stability**: there is no non-empty group `N'` and set `T ⊆ C` with `|N'| ≥ |T| n / k` and
`|A_i ∩ T| > |A_i ∩ W|` for all `i ∈ N'`. -/
def CoreCond (W : Finset ℕ) : Prop :=
  ¬∃ (N' : Finset (Fin I.n)) (T : Finset ℕ), N'.Nonempty ∧ T ⊆ I.C ∧
    T.card * I.n ≤ I.k * N'.card ∧ ∀ i ∈ N', (I.A i ∩ W).card < (I.A i ∩ T).card

end Instance

/-- The proportionality notion `PJR` (`PJR(I)` = committees satisfying PJR, Definition 2). -/
def PJR : ProportionalityNotion := ProportionalityNotion.ofPred fun I W => I.PJRCond W

/-- The proportionality notion `EJR` (Definition 2). -/
def EJR : ProportionalityNotion := ProportionalityNotion.ofPred fun I W => I.EJRCond W

/-- The proportionality notion `PJR+` (Definition 3). -/
def PJRPlus : ProportionalityNotion := ProportionalityNotion.ofPred fun I W => I.PJRPlusCond W

/-- The proportionality notion `EJR+` (Definition 3). -/
def EJRPlus : ProportionalityNotion := ProportionalityNotion.ofPred fun I W => I.EJRPlusCond W

/-- The proportionality notion `JR` (justified representation). -/
def JR : ProportionalityNotion := ProportionalityNotion.ofPred fun I W => I.JRCond W

/-- The proportionality notion `Core` (core-stable committees). -/
def Core : ProportionalityNotion := ProportionalityNotion.ofPred fun I W => I.CoreCond W

end AxiomaticProportionality


