-- Prove2me | Definitions.hex_b7.hex_af.Def_MmsApsXos_NormalForm
-- name    : MmsApsXos_NormalForm
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T20:19:51.886226+00:00
-- url     : https://prove2.me/theorems/b7afcbac-21b3-5f3a-97c8-789b6f0984a1
-- title:
--   Normal-form APS partitions, small items and Lemma A.3 sub-bundles
-- statement:
--   1. **Normal form (Lemma A.2, p. 20).** An APS-partition $\lambda$ of $(M,v,\rho)$ is in normal form if (1) its support has at most $|M|+1$ sets, (2) every support set $S$ has $v(S)=1$ and $v$ is additive on the subsets of $S$ ($v(T)=\sum_{e\in T}w_S(e)$ for $T\subseteq S$, $w_S\ge0$), and (3) every minimal bundle $T\subseteq M$ (removing any item lowers its value) lies in some support set.
--   2. **Small items (Claim A.1, p. 21):** $v(\{e\})<\alpha$ for every $e\in M$.
--   3. **Classes (Lemma A.3):** the remaining part $T$ of a support set is in class $\alpha$ if $v(T)<\alpha$, class $2\alpha$ if $\alpha\le v(T)<2\alpha$, class $3\alpha$ if $2\alpha\le v(T)<3\alpha$, class $1$ if $v(T)\ge3\alpha$.
--   4. **Lemma A.3 sub-bundles:** for class $3\alpha$, three subsets of $T$ of value $\ge\alpha$, each item in at most two; for class $1$, two disjoint subsets of $T$ of value $\ge\alpha$. A choice of sub-bundles for every support set is valid if it has these properties whenever such sub-bundles exist.
--   5. **Candidates** (the collection $\mathcal B$ of Algorithm 2, Lemma B.1, Algorithm 6): $T$ itself for class $2\alpha$, the chosen sub-bundles for classes $3\alpha$ and $1$.
--   6. **Remaining value** of a filtration $F$ ($F(S)\subseteq S$ what remains of $S$, Definition B.1): $\beta=\sum_S\lambda_S\,v(F(S))$.
--
--   **Formalization Note** Lemma A.2(2), "v(S) = v_S(S) for some linear function v_S defined only on the items of S", is read as additivity of $v$ on subsets of $S$, which is how the proofs use it (pp. 23, 37). Class $1$ is the paper's $S(4\alpha)$; for $\alpha\ge1/4$ and values at most $1$ the four classes are all classes (p. 22).
-- source:
--   Feige and Grinberg, On MMS, APS and XOS, arXiv:2605.08859v1, Lemma A.2, Claim A.1, Lemma A.3, Definition B.1, pp. 20–22, 33

import Mathlib
import Definitions.hex_17.hex_e4.Def_MmsApsXos_Shares

namespace MmsApsXos

/-!
# Normal-form APS partitions, small items and the sub-bundles of Lemma A.3

Feige and Grinberg, *On MMS, APS and XOS*, arXiv:2605.08859v1: Lemma A.2 (p. 20), Claim A.1
(p. 21), Lemma A.3 and the classes `S(M', tα)` (pp. 21–22), Definition B.1 (filtration and
remaining value, p. 33).

**Formalization Note.**
* `IsNormalAPSPartition M v ρ lam` is "an APS-partition satisfying Lemma A.2": it is an
  APS-partition of `(M, v, ρ)` (p. 4) with (1) at most `|M| + 1` sets in its support; (2) every
  support set `S` has `v(S) = 1` and `v` is additive on the subsets of `S` (it agrees there with a
  nonnegative additive function); (3) every minimal bundle `T ⊆ M` (removing any item lowers its
  value) lies inside some support set. Condition (2) is read as additivity of `v` on the subsets
  of `S`, which is how the proofs use it ("valuation v_j acts like an additive function on all
  S_j", p. 37; Claim B.1, p. 37; Lemma A.4, p. 23).
* Claim A.1 (small items) is `∀ e ∈ M, v {e} < α`.
* The classes of Lemma A.3 are by the value `x = v(T)` of the remaining part `T` of a support
  set: class `α` (`x < α`), class `2α` (`α ≤ x < 2α`), class `3α` (`2α ≤ x < 3α`) and class `1`
  (`3α ≤ x`), the paper's `S(4α) =: S(1)` (p. 22; for `α ≥ 1/4` and values `≤ 1` these are all
  classes, as the paper notes).
* `IsA3Split v a T Bs` says that the list `Bs` is a choice of the sub-bundles Lemma A.3 provides
  for `T`: three subsets of `T` of value `≥ a` covering each item at most twice when `T` is in
  class `3α`, two disjoint subsets of `T` of value `≥ a` when `T` is in class `1`. The algorithms
  choose such sub-bundles; every theorem quantifies over all choices.
* `remVal v lam F = ∑_S lam(S)·v(F S)` is the remaining value `β` of a filtration `F`
  (Definition B.1), where `F S ⊆ S` is what remains of the support set `S`.
-/

open Finset

/-- A minimal bundle (Lemma A.2(3)): removing any one of its items decreases its value. -/
def IsMinimalBundle {m : ℕ} (v : Finset (Fin m) → ℝ) (T : Finset (Fin m)) : Prop :=
  ∀ e ∈ T, v (T.erase e) < v T

/-- An APS-partition of `(M, v, ρ)` in the normal form of Lemma A.2 (p. 20). -/
def IsNormalAPSPartition {m : ℕ} (M : Finset (Fin m)) (v : Finset (Fin m) → ℝ) (ρ : ℝ)
    (lam : Finset (Fin m) → ℝ) : Prop :=
  IsAPSPartition M v ρ lam ∧
    (Finset.univ.filter (fun S : Finset (Fin m) => 0 < lam S)).card ≤ M.card + 1 ∧
    (∀ S, 0 < lam S → v S = 1 ∧
      ∃ w : Fin m → ℝ, (∀ e, 0 ≤ w e) ∧ ∀ T, T ⊆ S → v T = ∑ e ∈ T, w e) ∧
    ∀ T, T ⊆ M → IsMinimalBundle v T → ∃ S, 0 < lam S ∧ T ⊆ S

/-- Claim A.1 (p. 21): every item of `M` is small, `v({e}) < α`. -/
def SmallItems {m : ℕ} (M : Finset (Fin m)) (v : Finset (Fin m) → ℝ) (α : ℝ) : Prop :=
  ∀ e ∈ M, v {e} < α

/-- `Bs` is a choice of the sub-bundles of Lemma A.3 (pp. 21–22) for a set `T` at threshold `a`:
three sub-bundles of value `≥ a`, each item in at most two, when `2a ≤ v T < 3a`; two disjoint
sub-bundles of value `≥ a` when `3a ≤ v T`. Other classes impose nothing. -/
def IsA3Split {m : ℕ} (v : Finset (Fin m) → ℝ) (a : ℝ) (T : Finset (Fin m))
    (Bs : List (Finset (Fin m))) : Prop :=
  (2 * a ≤ v T → v T < 3 * a →
    Bs.length = 3 ∧ (∀ B ∈ Bs, B ⊆ T ∧ a ≤ v B) ∧
      ∀ e : Fin m, (Bs.filter (fun B => decide (e ∈ B))).length ≤ 2) ∧
  (3 * a ≤ v T →
    Bs.length = 2 ∧ (∀ B ∈ Bs, B ⊆ T ∧ a ≤ v B) ∧ Bs.Pairwise Disjoint)

/-- A choice `split S` of Lemma A.3 sub-bundles for every support set `S` of `lam` whose remaining
part is `F S`: whenever sub-bundles with the properties of Lemma A.3 exist, the chosen list has
them. -/
def IsValidSplit {m : ℕ} (v : Finset (Fin m) → ℝ) (a : ℝ) (lam : Finset (Fin m) → ℝ)
    (F : Finset (Fin m) → Finset (Fin m)) (split : Finset (Fin m) → List (Finset (Fin m))) :
    Prop :=
  ∀ S, 0 < lam S → (∃ Bs, IsA3Split v a (F S) Bs) → IsA3Split v a (F S) (split S)

/-- The collection `B` of candidate bundles built from a filtration `F` (Algorithm 2 lines 5–10,
Lemma B.1, Algorithm 6 line 6): the remaining part `F S` of a class-`2α` support set, and the
chosen Lemma A.3 sub-bundles of class-`3α` and class-`1` support sets. -/
def IsA3Candidate {m : ℕ} (v : Finset (Fin m) → ℝ) (a : ℝ) (lam : Finset (Fin m) → ℝ)
    (F : Finset (Fin m) → Finset (Fin m)) (split : Finset (Fin m) → List (Finset (Fin m)))
    (B : Finset (Fin m)) : Prop :=
  ∃ S, 0 < lam S ∧
    ((a ≤ v (F S) ∧ v (F S) < 2 * a ∧ B = F S) ∨ (2 * a ≤ v (F S) ∧ B ∈ split S))

/-- The remaining value `β = ∑_S λ(S)·v(F S)` of a filtration `F` (Definition B.1, p. 33). -/
noncomputable def remVal {m : ℕ} (v : Finset (Fin m) → ℝ) (lam : Finset (Fin m) → ℝ)
    (F : Finset (Fin m) → Finset (Fin m)) : ℝ :=
  ∑ S, lam S * v (F S)

end MmsApsXos


