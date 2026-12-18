-- Prove2me | Definitions.hex_67.hex_53.Def_LearnFairAlloc_Model
-- name    : LearnFairAlloc_Model
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:52:31.652579+00:00
-- url     : https://prove2.me/theorems/6753a7b2-bd7a-5351-9aed-ff12669caf7b
-- title:
--   Monotone goods valuations, allocations, EF1 (Definition 1), almost-contiguous (Definition 7) and contiguous allocations
-- statement:
--   A valuation of an agent is a real function $u$ on the bundles of a finite item set. It is a *monotone goods valuation* if $u(\emptyset)=0$, $u(S)\ge 0$ for every bundle and $S\subseteq T$ implies $u(S)\le u(T)$. An *allocation* $A=(A_i)_{i}$ gives each agent a bundle; the bundles are pairwise disjoint and cover every item, and they may be empty.
--
--   Agent $i$ *EF1-envies* agent $j$ (Definition 1), written $A_i\prec^{EF1}_i A_j$, if $v_i(A_i)<v_i(A_j)$ and $v_i(A_i\setminus\{x\})<v_i(A_j\setminus\{x\})$ for every $x\in A_i\cup A_j$. The allocation is *EF1* if no ordered pair $(i,j)$ has $A_i\prec^{EF1}_i A_j$.
--
--   For the order-dependent notions the items are $0,1,\dots,m-1$ (type `Fin m`) in their natural order. For integers $L,R$ the interval $[L,R]$ is the set of items $x$ with $L\le x\le R$; it is empty when $R<L$. A bundle $S$ is *almost-contiguous* (Definition 7) if $[L,R]\subseteq S$ and $|S\setminus[L,R]|\le 1$ for some $L,R$: an interval, possibly empty, plus at most one further item anywhere. An allocation is almost-contiguous if every bundle is. A bundle is an *interval bundle* if it equals some $[L,R]$, and an allocation is *contiguous* if every bundle is an interval bundle.
-- source:
--   Liu, Kempe and Micha, Learning Fair Allocation of Indivisible Items from Limited Feedback, arXiv:2606.31457v3, Section 2 and Definition 1, p. 6 (PDF 7); Definition 7, p. 16 (PDF 17); contiguous allocations, p. 14 (PDF 15)

import Mathlib

/-!
# Model, EF1, almost-contiguous and contiguous allocations

Xinyu Liu, David Kempe and Evi Micha, *Learning Fair Allocation of Indivisible Items from Limited
Feedback*, arXiv:2606.31457v3: Section 2, p. 6 (PDF 7) (model, goods setting, monotone
valuations, allocations, Definition 1: EF1); Section 5.1, p. 16 (PDF 17) (interval notation and
Definition 7: almost-contiguous allocations); Section 4.2, p. 14 (PDF 15) (contiguous
allocations).

Conventions.
* A valuation of an agent is a real function on finite bundles `Finset α`.
* An allocation `A : ι → Finset α` assigns a bundle to every agent; bundles are pairwise
  disjoint and cover every item (they may be empty).
* For the order-dependent notions the items are `Fin m` in their natural order; item `x : Fin m`
  sits at position `x.val` (the paper numbers the positions `1, …, m`; the shift is immaterial
  since interval endpoints range over all of `ℤ`).
-/

namespace LearnFairAlloc

/-- A valuation for goods in the monotone class (p. 6, PDF 7): `u ∅ = 0`, all values are
nonnegative (goods setting), and `S ⊆ T → u S ≤ u T`. -/
def IsMonotoneGoodsValuation {α : Type*} (u : Finset α → ℝ) : Prop :=
  u ∅ = 0 ∧ (∀ S, 0 ≤ u S) ∧ ∀ S T : Finset α, S ⊆ T → u S ≤ u T

/-- `A` is an allocation (p. 6, PDF 7): the bundles are pairwise disjoint and every item lies in
some bundle. Empty bundles are allowed. -/
def IsAllocation {ι α : Type*} (A : ι → Finset α) : Prop :=
  (∀ i j, i ≠ j → Disjoint (A i) (A j)) ∧ ∀ x : α, ∃ i, x ∈ A i

/-- Definition 1 (p. 6, PDF 7): agent `i` EF1-envies agent `j` under `A`, written
`A_i ≺^EF1_i A_j`: `v_i(A_i) < v_i(A_j)` and `v_i(A_i \ {x}) < v_i(A_j \ {x})` for every
`x ∈ A_i ∪ A_j`. -/
def EF1Envies {ι α : Type*} [DecidableEq α] (v : ι → Finset α → ℝ) (A : ι → Finset α)
    (i j : ι) : Prop :=
  v i (A i) < v i (A j) ∧ ∀ x ∈ A i ∪ A j, v i ((A i).erase x) < v i ((A j).erase x)

/-- Definition 1 (p. 6, PDF 7): `A` is EF1 if no ordered pair `(i, j)` has `A_i ≺^EF1_i A_j`. -/
def IsEF1 {ι α : Type*} [DecidableEq α] (v : ι → Finset α → ℝ) (A : ι → Finset α) : Prop :=
  ∀ i j, ¬ EF1Envies v A i j

/-- The interval `[L, R] = {j ∈ ℤ | L ≤ j ≤ R}` of item positions (p. 16, PDF 17), as a set of
items `Fin m`; it is empty when `R < L`. -/
def itv (m : ℕ) (L R : ℤ) : Finset (Fin m) :=
  Finset.univ.filter fun x : Fin m => L ≤ (x.val : ℤ) ∧ (x.val : ℤ) ≤ R

/-- A bundle is an interval plus at most one additional item (Definition 7, p. 16, PDF 17):
there are `L, R` with `[L, R] ⊆ S` and `|S \ [L, R]| ≤ 1`. The interval may be empty. -/
def IsAlmostContiguousBundle {m : ℕ} (S : Finset (Fin m)) : Prop :=
  ∃ L R : ℤ, itv m L R ⊆ S ∧ (S \ itv m L R).card ≤ 1

/-- Definition 7 (p. 16, PDF 17): every bundle of `A` is almost-contiguous with respect to the
order of `Fin m`. -/
def IsAlmostContiguous {n m : ℕ} (A : Fin n → Finset (Fin m)) : Prop :=
  ∀ i, IsAlmostContiguousBundle (A i)

/-- A bundle is an interval of consecutive items (possibly empty). -/
def IsIntervalBundle {m : ℕ} (S : Finset (Fin m)) : Prop :=
  ∃ L R : ℤ, S = itv m L R

/-- A contiguous allocation (p. 14, PDF 15): each agent receives a block of consecutive items. -/
def IsContiguous {n m : ℕ} (A : Fin n → Finset (Fin m)) : Prop :=
  ∀ i, IsIntervalBundle (A i)

end LearnFairAlloc


