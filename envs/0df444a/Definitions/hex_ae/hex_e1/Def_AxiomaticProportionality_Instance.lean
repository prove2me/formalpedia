-- Prove2me | Definitions.hex_ae.hex_e1.Def_AxiomaticProportionality_Instance
-- name    : AxiomaticProportionality_Instance
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:32:51.323492+00:00
-- url     : https://prove2.me/theorems/aee1fa41-e1d5-5f16-973a-355e03cbd423
-- title:
--   Approval-based multiwinner instances, committees, proportionality notions, refinement, univ, empt and restriction
-- statement:
--   An **instance** $\mathcal I=(N,A,C,k)$ has voters $N=[n]$ with $n\ge1$, a finite candidate set $C$ with $m=|C|$, approval ballots $A_i\subseteq C$ (possibly empty) and a committee size $k\in\mathbb N^+$ with $m\ge k$. The **support** of $c$ is $N_c=\{i\in N: c\in A_i\}$. A **committee** is a set $W\in\binom Ck$. A group $N'\subseteq N$ is **$\ell$-large** if $|N'|\ge \ell n/k$ and **$\ell$-cohesive** if $|\bigcap_{i\in N'}A_i|\ge\ell$.
--
--   A **proportionality notion** $f$ maps every instance to a set $f(\mathcal I)\subseteq\binom Ck$ of committees. $f$ **refines** $f'$ ($f\subseteq f'$) if $f(\mathcal I)\subseteq f'(\mathcal I)$ for every instance. The **universal notion** selects all of $\binom Ck$ and the **empty notion** selects none. For $C'\subseteq C$ with $|C'|\ge k$, the **restriction** is $\mathcal I|_{C'}=(N,(A_i\cap C')_i,C',k)$. Voter relabellings $A^\pi_{\pi(i)}=A_i$ and candidate relabellings $\sigma(A)_i=\sigma(A_i)$ are also provided.
--
--   **Formalization Note.** Voters are `Fin n` and candidates are natural numbers, so every finite candidate set is reachable up to renaming. Thresholds are cross-multiplied: $\ell n\le k|N'|$.
-- source:
--   Dong, Peters, An Axiomatic Analysis of Proportionality Notions in Approval-Based Multiwinner Voting, arXiv:2605.04612v1, §2.1 and Definition 1, printed p. 4 (PDF p. 5); Definition 1 on printed p. 5

import Mathlib

/-!
# Approval-based multiwinner instances and proportionality notions (Dong–Peters)

*An Axiomatic Analysis of Proportionality Notions in Approval-Based Multiwinner Voting*,
arXiv:2605.04612v1, §2.1, printed p. 4 (PDF p. 5): instances `I = (N, A, C, k)`, supports `N_c`,
committees `W ∈ (C choose k)`, proportionality notions, refinement, the trivial notions `univ` and
`empt`, and the restriction `I|C'`.
-/

namespace AxiomaticProportionality

/-- An **instance** `I = (N, A, C, k)` of approval-based multiwinner voting (§2.1, printed p. 4,
PDF p. 5): voters `N = [n]` with `n ≥ 1` (encoded as `Fin n`), a finite set of candidates `C`
(a finite set of natural numbers, so that every finite candidate set is reachable up to renaming),
an approval ballot `A i ⊆ C` for every voter (possibly empty), and a committee size `k ∈ ℕ⁺` with
`m = |C| ≥ k`. -/
structure Instance where
  /-- the number of voters `n`; the voters are `Fin n` -/
  n : ℕ
  /-- `n ∈ ℕ⁺` -/
  n_pos : 0 < n
  /-- the candidate set `C` -/
  C : Finset ℕ
  /-- the approval ballot `A_i ⊆ C` of voter `i` -/
  A : Fin n → Finset ℕ
  /-- ballots are subsets of `C` -/
  A_subset : ∀ i, A i ⊆ C
  /-- the committee size `k` -/
  k : ℕ
  /-- `k ∈ ℕ⁺` -/
  k_pos : 0 < k
  /-- `m ≥ k` for every instance -/
  k_le_card : k ≤ C.card

namespace Instance

variable (I : Instance)

/-- `W` is a **committee** of `I`: `W ∈ (C choose k)`, i.e. `W ⊆ C` and `|W| = k`. -/
def IsCommittee (W : Finset ℕ) : Prop := W ⊆ I.C ∧ W.card = I.k

/-- The **support** `N_c = {i ∈ N : c ∈ A_i}` of a candidate `c`. -/
def supporters (c : ℕ) : Finset (Fin I.n) := Finset.univ.filter (fun i => c ∈ I.A i)

/-- A group `N'` is **`ℓ`-large** if `|N'| ≥ ℓ n / k` (Definition 1, printed p. 5, PDF p. 6),
written without division as `ℓ · n ≤ k · |N'|` (`k > 0`). -/
def IsLarge (ℓ : ℕ) (N' : Finset (Fin I.n)) : Prop := ℓ * I.n ≤ I.k * N'.card

/-- The commonly approved candidates `⋂_{i ∈ N'} A_i` of a group `N'` (taken inside `C`; for a
non-empty group this is exactly the intersection of the ballots). -/
def commonApprovals (N' : Finset (Fin I.n)) : Finset ℕ :=
  I.C.filter (fun c => ∀ i ∈ N', c ∈ I.A i)

/-- A group `N'` is **`ℓ`-cohesive** if `|⋂_{i ∈ N'} A_i| ≥ ℓ` (Definition 1). -/
def IsCohesive (ℓ : ℕ) (N' : Finset (Fin I.n)) : Prop := ℓ ≤ (I.commonApprovals N').card

/-- The approved winners of a group, `⋃_{i ∈ N'} (A_i ∩ W)`. -/
def groupWinners (W : Finset ℕ) (N' : Finset (Fin I.n)) : Finset ℕ :=
  N'.biUnion (fun i => I.A i ∩ W)

/-- The instance `(N, A', C, k)` obtained by replacing the approval profile by `A'`
(with `A'_i ⊆ C` for all voters). -/
def withProfile (A' : Fin I.n → Finset ℕ) (h : ∀ i, A' i ⊆ I.C) : Instance where
  n := I.n
  n_pos := I.n_pos
  C := I.C
  A := A'
  A_subset := h
  k := I.k
  k_pos := I.k_pos
  k_le_card := I.k_le_card

/-- The **restriction** `I|C' = (N, A|C', C', k)` with `A|C' = (A_i ∩ C')_{i ∈ N}`
(§2.1, printed p. 4, PDF p. 5); it is a valid instance when `|C'| ≥ k`. -/
def restrict (C' : Finset ℕ) (h : I.k ≤ C'.card) : Instance where
  n := I.n
  n_pos := I.n_pos
  C := C'
  A := fun i => I.A i ∩ C'
  A_subset := fun _ => Finset.inter_subset_right
  k := I.k
  k_pos := I.k_pos
  k_le_card := h

/-- The voter-relabelled instance `(N, A^π, C, k)` with `A^π_{π(i)} := A_i` for a permutation
`π : N → N` (Definition 25, printed p. 33, PDF p. 34). -/
def permute (π : Equiv.Perm (Fin I.n)) : Instance where
  n := I.n
  n_pos := I.n_pos
  C := I.C
  A := fun j => I.A (π.symm j)
  A_subset := fun _ => I.A_subset _
  k := I.k
  k_pos := I.k_pos
  k_le_card := I.k_le_card

/-- The candidate-relabelled instance `(N, σ(A), Ĉ, k)` with `Ĉ = σ(C)` and
`σ(A)_i = {σ(c) | c ∈ A_i}` for a map `σ` that is injective on `C` (Definition 26, printed p. 33,
PDF p. 34). Every bijection `C → Ĉ` onto a finite set `Ĉ ⊆ ℕ` arises this way. -/
def rename (σ : ℕ → ℕ) (hσ : Set.InjOn σ (I.C : Set ℕ)) : Instance where
  n := I.n
  n_pos := I.n_pos
  C := I.C.image σ
  A := fun i => (I.A i).image σ
  A_subset := fun i => Finset.image_subset_image (I.A_subset i)
  k := I.k
  k_pos := I.k_pos
  k_le_card := by rw [Finset.card_image_of_injOn hσ]; exact I.k_le_card

end Instance

/-- A **proportionality notion** `f` maps every instance `I ∈ ℑ` to a set of committees
`f(I) ⊆ (C choose k)` (§2.1, printed p. 4, PDF p. 5). -/
structure ProportionalityNotion where
  /-- the set `f(I)` of committees that satisfy the notion in `I` -/
  sel : Instance → Set (Finset ℕ)
  /-- `f(I) ⊆ (C choose k)` -/
  sel_committee : ∀ (I : Instance) (W : Finset ℕ), W ∈ sel I → I.IsCommittee W

instance : CoeFun ProportionalityNotion (fun _ => Instance → Set (Finset ℕ)) :=
  ⟨ProportionalityNotion.sel⟩

namespace ProportionalityNotion

/-- The proportionality notion selecting the committees `W ∈ (C choose k)` with property `P I W`. -/
def ofPred (P : (I : Instance) → Finset ℕ → Prop) : ProportionalityNotion where
  sel := fun I => {W | I.IsCommittee W ∧ P I W}
  sel_committee := fun _ _ h => h.1

end ProportionalityNotion

/-- `f` is a **refinement** of `g` (`f ⊆ g`): `f(I) ⊆ g(I)` for every instance `I`
(§2.1, printed p. 4, PDF p. 5). Equivalently `g` coarsens `f`. -/
def Refines (f g : ProportionalityNotion) : Prop := ∀ I : Instance, f I ⊆ g I

/-- The **universal notion** `univ(N, A, C, k) = (C choose k)`. -/
def univNotion : ProportionalityNotion := ProportionalityNotion.ofPred fun _ _ => True

/-- The **empty notion** `empt(N, A, C, k) = ∅`. -/
def emptNotion : ProportionalityNotion := ProportionalityNotion.ofPred fun _ _ => False

end AxiomaticProportionality


