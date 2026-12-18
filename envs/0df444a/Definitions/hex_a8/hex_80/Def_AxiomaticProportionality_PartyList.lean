-- Prove2me | Definitions.hex_a8.hex_80.Def_AxiomaticProportionality_PartyList
-- name    : AxiomaticProportionality_PartyList
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:36:19.228722+00:00
-- url     : https://prove2.me/theorems/a88023a1-ff54-5e76-92c8-f57439f39d10
-- title:
--   Party-list instances, LQ(I), lower quota for party-lists (Definition 4) and lower quota extension (Definition 5)
-- statement:
--   $\mathcal I$ is a **party-list instance** if $C$ can be partitioned into non-empty parties $C_1,\dots,C_p$ such that every ballot equals one party. $N_x=\{i: A_i=C_x\}$ and $n_x=|N_x|$. **$\mathrm{LQ}(\mathcal I)$** is the set of committees $W$ with $|W\cap C_x|\ge\min(\lfloor k n_x/n\rfloor,|C_x|)$ for all parties.
--
--   **Definition 4.** $f$ satisfies **lower quota (for party-lists)** if $f(\mathcal I)\subseteq\mathrm{LQ}(\mathcal I)$ for every party-list instance. **Definition 5.** $f$ is a **lower quota extension** if $f(\mathcal I)=\mathrm{LQ}(\mathcal I)$ for every party-list instance.
--
--   **Formalization Note.** The lower-quota bound is stated for the party $A_i$ of every voter $i$, with $n_x=|\{j:A_j=A_i\}|$. Parties without voters impose $\min(0,\cdot)=0$, so this is the same set on party-list instances.
-- source:
--   Dong, Peters, An Axiomatic Analysis of Proportionality Notions in Approval-Based Multiwinner Voting, arXiv:2605.04612v1, §2.1, §3.1, Definitions 4 and 5, printed p. 4 (PDF p. 5); LQ and Definitions 4–5 on printed pp. 6–7 (PDF pp. 7–8)

import Mathlib
import Definitions.hex_ae.hex_e1.Def_AxiomaticProportionality_Instance

/-!
# Party-list instances, `LQ(I)` and the lower quota axioms (Dong–Peters)

arXiv:2605.04612v1, §2.1 (printed p. 4, PDF p. 5) and §3.1 (printed pp. 6–7, PDF pp. 7–8):
party-list instances, the set `LQ(I)` of committees meeting lower quota, Definition 4 (lower quota
for party-lists) and Definition 5 (lower quota extension).
-/

namespace AxiomaticProportionality

namespace Instance

variable (I : Instance)

/-- `I` is a **party-list instance** (§2.1, printed p. 4, PDF p. 5): the candidate set `C` can be
partitioned into non-empty parties `C_1, …, C_p` such that every ballot `A_i` equals one of the
parties. -/
def IsPartyList : Prop :=
  ∃ P : Finset (Finset ℕ), (∀ p ∈ P, p.Nonempty) ∧
    (P : Set (Finset ℕ)).PairwiseDisjoint id ∧ P.biUnion id = I.C ∧ ∀ i, I.A i ∈ P

/-- The voters `N_x = {j ∈ N : A_j = C_x}` of the party `C_x = A_i` of voter `i`. -/
def partyVoters (i : Fin I.n) : Finset (Fin I.n) := Finset.univ.filter (fun j => I.A j = I.A i)

/-- **`LQ(I)`** (§3.1, printed p. 6, PDF p. 7): the committees `W` with
`|W ∩ C_x| ≥ min(⌊k n_x / n⌋, |C_x|)` for all parties `C_x`. A party approved by voter `i` is
`C_x = A_i` with `n_x = |{j : A_j = A_i}|`; a party without voters has `n_x = 0` and imposes no
constraint, so the condition is stated for the party of every voter. -/
def LQ : Set (Finset ℕ) :=
  {W | I.IsCommittee W ∧
    ∀ i : Fin I.n, min (I.k * (I.partyVoters i).card / I.n) (I.A i).card ≤ (W ∩ I.A i).card}

end Instance

/-- **Definition 4** (printed p. 6, PDF p. 7). A proportionality notion `f` satisfies **lower quota
(for party-lists)** if `f(I) ⊆ LQ(I)` for every party-list instance `I`. -/
def LowerQuota (f : ProportionalityNotion) : Prop :=
  ∀ I : Instance, I.IsPartyList → f I ⊆ I.LQ

/-- **Definition 5** (printed p. 7, PDF p. 8). `f` is a **lower quota extension** if
`f(I) = LQ(I)` for every party-list instance `I`. -/
def LowerQuotaExtension (f : ProportionalityNotion) : Prop :=
  ∀ I : Instance, I.IsPartyList → f I = I.LQ

end AxiomaticProportionality


