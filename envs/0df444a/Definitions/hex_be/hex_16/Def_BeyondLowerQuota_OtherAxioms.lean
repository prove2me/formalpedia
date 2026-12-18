-- Prove2me | Definitions.hex_be.hex_16.Def_BeyondLowerQuota_OtherAxioms
-- name    : BeyondLowerQuota_OtherAxioms
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:05:10.076702+00:00
-- url     : https://prove2.me/theorems/be16b9ac-e638-555b-b01f-d20a2e0879c9
-- title:
--   Definitions 12–14 — fully justified representation, perfect representation, priceability
-- statement:
--   **Definition 12.** For $\ell\in\mathbb N_{>0}$ and $C'\subseteq C$, a group $N'\subseteq N$ is weakly $(\ell,C')$-cohesive if $|N'|\ge|C'|\cdot n/k$ and $|A_i\cap C'|\ge\ell$ for all $i\in N'$. $W$ satisfies **fully justified representation (FJR)** if every weakly $(\ell,C')$-cohesive group $N'$ has some $i\in N'$ with $|A_i\cap W|\ge\ell$.
--
--   **Definition 13.** $W$ satisfies **perfect representation** if $N$ can be partitioned into $k$ disjoint groups of size $n/k$, each assigned a distinct candidate $c_i\in W$ approved by every member of its group.
--
--   **Definition 14.** $W$ is **priceable** if there are a budget $b>0$ and payments $p_i:C\to[0,1]$ with (1) $\sum_c p_i(c)\le b$; (2) $p_i(c)=0$ for $c\notin A_i$; (3) $\sum_i p_i(c)=\mathbf 1[c\in W]$; (4) $\sum_{i\in N(c)}\big(b-\sum_{d\in W}p_i(d)\big)\le1$ for each $c\notin W$.
--
--   **Formalization Note** Weakly cohesive groups are nonempty. Read literally, $N'=\emptyset$ is weakly $(\ell,\emptyset)$-cohesive and FJR would demand some $i\in\emptyset$, so no committee could satisfy FJR; groups are nonempty in Peters et al. (2021). Perfect representation is encoded by a group index $g:N\to[k]$ with every group of size $n/k$ and an injective assignment $f:[k]\to W$ with $f(g(i))\in A_i$.
-- source:
--   Baychkov, Lackner, Maly, Nardi, Peters, Beyond Lower Quota: Avoiding Overrepresentation in Multi-Winner Voting, arXiv:2606.19968v1, Definitions 12–14, printed p. 30, PDF p. 31

import Mathlib
import Definitions.hex_ee.hex_32.Def_BeyondLowerQuota_Election

/-!
# Fully justified representation, perfect representation and priceability
(arXiv:2606.19968v1, Definitions 12–14, printed p. 30, PDF p. 31)
-/

namespace BeyondLowerQuota

variable {V C : Type*} [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]

namespace Election

variable (E : Election V C)

/-- **Definition 12** (PDF p. 31): for `ℓ ∈ ℕ_{>0}` and `C' ⊆ C`, a group `N' ⊆ N` is
**weakly `(ℓ, C')`-cohesive** if `|N'| ≥ |C'| · n/k` and `|A_i ∩ C'| ≥ ℓ` for all `i ∈ N'`.

**Formalization Note** The group is required to be nonempty. Read literally, the empty group is
weakly `(ℓ, ∅)`-cohesive, and FJR would then demand some `i ∈ ∅`, so no committee would satisfy
FJR; groups in Peters et al. (2021) are nonempty. -/
def IsWeaklyCohesive (ℓ : ℕ) (C' : Finset C) (N' : Finset V) : Prop :=
  N'.Nonempty ∧ (C'.card : ℝ) * (Fintype.card V : ℝ) / (E.k : ℝ) ≤ (N'.card : ℝ) ∧
    ∀ i ∈ N', ℓ ≤ (E.A i ∩ C').card

/-- **Fully justified representation** (Definition 12, PDF p. 31): for every `ℓ ∈ ℕ_{>0}`, every
`C' ⊆ C` and every weakly `(ℓ, C')`-cohesive group `N'` there is some `i ∈ N'` with
`|A_i ∩ W| ≥ ℓ`. -/
def FJR (W : Finset C) : Prop :=
  ∀ (ℓ : ℕ) (C' : Finset C) (N' : Finset V), 1 ≤ ℓ → E.IsWeaklyCohesive ℓ C' N' →
    ∃ i ∈ N', ℓ ≤ E.sat W i

/-- **Definition 13** (PDF p. 31): `W` satisfies **perfect representation** if `N` can be
partitioned into `k` disjoint groups `(N_t)_{t ∈ [k]}` of size `n/k` and each group `N_t` can be
assigned a distinct candidate `c_t ∈ W` with `c_t ∈ ⋂_{j ∈ N_t} A_j`. The partition is given by the
group index `g i ∈ [k]` of each voter, the assignment by an injective `f : [k] → W`. -/
def PerfectRep (W : Finset C) : Prop :=
  ∃ (g : V → Fin E.k) (f : Fin E.k → C),
    (∀ t : Fin E.k,
      (E.k : ℝ) * ((Finset.univ.filter (fun i => g i = t)).card : ℝ) = (Fintype.card V : ℝ)) ∧
    Function.Injective f ∧ (∀ t, f t ∈ W) ∧ ∀ i : V, f (g i) ∈ E.A i

/-- **Definition 14** (PDF p. 31): a committee is **priceable** if there exist a per-voter budget
`b ∈ ℝ_{>0}` and payment functions `p_i : C → [0, 1]` such that (1) `∑_{c ∈ C} p_i(c) ≤ b` for each
`i`; (2) `p_i(c) = 0` for `c ∉ A_i`; (3) `∑_{i ∈ N} p_i(c) = 1[c ∈ W]`; (4)
`∑_{i ∈ N(c)} (b − ∑_{d ∈ W} p_i(d)) ≤ 1` for each `c ∉ W`. The budget is not fixed to `k/n`. -/
def Priceable (W : Finset C) : Prop :=
  ∃ (b : ℝ) (p : V → C → ℝ), 0 < b ∧ (∀ i c, 0 ≤ p i c ∧ p i c ≤ 1) ∧
    (∀ i, ∑ c, p i c ≤ b) ∧ (∀ i c, c ∉ E.A i → p i c = 0) ∧
    (∀ c, ∑ i, p i c = if c ∈ W then 1 else 0) ∧
    ∀ c, c ∉ W → ∑ i ∈ E.supporters c, (b - ∑ d ∈ W, p i d) ≤ 1

end Election

end BeyondLowerQuota


