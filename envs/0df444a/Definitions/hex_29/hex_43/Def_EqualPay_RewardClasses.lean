-- Prove2me | Definitions.hex_29.hex_43.Def_EqualPay_RewardClasses
-- name    : EqualPay_RewardClasses
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:41:07.719674+00:00
-- url     : https://prove2.me/theorems/2943cbef-1fec-57ae-8782-2cd7a4af7931
-- title:
--   Reward classes: additive, gross substitutes, coverage, submodular, XOS, subadditive
-- statement:
--   For $f:2^T\to\mathbb R$ (p. 10): **additive** $f(S)=\sum_{a\in S}f(\{a\})$; **gross substitutes**: for price vectors $p\le q$ and every demand bundle $S^\star$ at $p$ some demand bundle $S'$ at $q$ contains $S^\star\cap\{j: p_j=q_j\}$; **coverage**: $f(S)=\sum_{u\in h(S)}w(u)$ for a finite universe, weights $w\ge0$ and $h:T\to2^U$; **submodular**: $f(a\mid S')\ge f(a\mid S)$ for $S'\subseteq S$, $a\notin S$; **XOS**: $f(S)=\max_{\ell\in L}\ell(S)$ for a non-empty finite family $L$ of additive functions with non-negative coefficients; **subadditive**: $f(S\cup S')\le f(S)+f(S')$.
--
--   **Formalization Note** XOS clauses are taken non-negative (the standard convention; Lemma 2.7 and subadditivity of XOS need it). Matroid rank functions appear only in Theorem 4.11, through the explicitly encoded partition-matroid instances of `EqualPay.Explicit`.
-- source:
--   Michal Feldman, Yoav Gal-Tzur, Tomasz Ponitka, Maya Schlesinger, Equal-Pay Contracts, arXiv:2601.15478v2, §2.1, p. 10

import Mathlib
import Definitions.hex_e7.hex_c4.Def_EqualPay_Model

set_option autoImplicit false

namespace EqualPay

variable {m : ℕ}

/-- **Additive** (p. 10): `f(S) = Σ_{a ∈ S} f({a})`. -/
def IsAdditive (f : Finset (Fin m) → ℝ) : Prop := ∀ S, f S = ∑ a ∈ S, f {a}

/-- **Gross substitutes** (p. 10), the paper's price-vector definition: for price vectors `p ≤ q` and any demand
bundle `S⋆` at `p` there is a demand bundle `S'` at `q` with `S⋆ ∩ {j | p_j = q_j} ⊆ S'`. -/
def IsGrossSubstitutes (f : Finset (Fin m) → ℝ) : Prop :=
  ∀ (p q : Fin m → ℝ) (S : Finset (Fin m)), p ≤ q → IsDemand f p S →
    ∃ S' : Finset (Fin m), IsDemand f q S' ∧ S.filter (fun j => p j = q j) ⊆ S'

/-- **Coverage** (p. 10): a finite universe `U` (here `Fin K`), weights `w : U → ℝ_{≥0}` and `h : T → 2^U` with
`f(S) = Σ_{u ∈ h(S)} w(u)`, `h(S) = ⋃_{i ∈ S} h({i})`. -/
def IsCoverage (f : Finset (Fin m) → ℝ) : Prop :=
  ∃ (K : ℕ) (w : Fin K → ℝ) (h : Fin m → Finset (Fin K)),
    (∀ u, 0 ≤ w u) ∧ ∀ S, f S = ∑ u ∈ S.biUnion h, w u

/-- **Submodular** (p. 10): for `S' ⊆ S ⊆ T` and `a ∉ S`, `f(a | S') ≥ f(a | S)`. -/
def IsSubmodular (f : Finset (Fin m) → ℝ) : Prop :=
  ∀ S' S : Finset (Fin m), ∀ a : Fin m, S' ⊆ S → a ∉ S →
    f (insert a S) - f S ≤ f (insert a S') - f S'

/-- **XOS** (p. 10): `f(S) = max_{ℓ ∈ L} ℓ(S)` for a finite, non-empty family `L` of additive functions with
non-negative coefficients (the clauses `w k : T → ℝ_{≥0}`, `k ∈ Fin K`, `K ≥ 1`).

**Formalization Note** The page says "a finite collection of additive functions"; the clauses are taken
non-negative, the standard convention for XOS valuations (used by Lemma 2.7 and subadditivity). -/
def IsXOS (f : Finset (Fin m) → ℝ) : Prop :=
  ∃ (K : ℕ) (hK : 0 < K) (w : Fin K → Fin m → ℝ), (∀ k j, 0 ≤ w k j) ∧
    ∀ S, f S = (Finset.univ : Finset (Fin K)).sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hK⟩⟩)
      (fun k => ∑ j ∈ S, w k j)

/-- **Subadditive** (p. 10): `f(S) + f(S') ≥ f(S ∪ S')`. -/
def IsSubadditive (f : Finset (Fin m) → ℝ) : Prop := ∀ S S' : Finset (Fin m), f (S ∪ S') ≤ f S + f S'

end EqualPay


