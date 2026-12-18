-- Prove2me | Definitions.hex_2c.hex_95.Def_BudgetWelfare_MovingPhantom
-- name    : BudgetWelfare_MovingPhantom
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:17:21.503659+00:00
-- url     : https://prove2.me/theorems/2c952a06-4d8e-55ea-9215-9c20d1924c9f
-- title:
--   Phantom systems, medians, times of normalization and moving-phantom mechanisms
-- statement:
--   A **phantom system** $F_n = \{f_k \mid k = 0,\dots,n\}$ consists of $n+1$ non-decreasing continuous functions $f_k : [0,1] \to [0,1]$ with $f_k(0) = 0$, $f_k(1) \ge 1 - k/n$ (footnote 2) and $f_0(t) \ge \dots \ge f_n(t)$. A family $F = \{F_n\}$ induces the **moving-phantom mechanism** $A^F$: for a profile with $n$ voters, at a time of normalization $t^\star \in [0,1]$, where $\sum_j \mathrm{med}(f_0(t^\star),\dots,f_n(t^\star),p_{1,j},\dots,p_{n,j}) = 1$, it returns $a_j = \mathrm{med}(f_0(t^\star),\dots,f_n(t^\star),p_{1,j},\dots,p_{n,j})$. The median of $2n+1$ values is the $(n+1)$-th smallest. A mechanism is a **moving-phantom mechanism** if it is induced in this way by some family of phantom systems.
--
--   **Formalization Note** The existence of a normalization time and the uniqueness of the induced allocation are cited by the paper from Freeman et al. (2021). `movingPhantom F` (the named mechanism $A^F$) picks a normalization time by `Classical.choose`; if none existed it would return the uniform vector (a branch that the cited existence result excludes). `IsMPOutput` and `InducedBy` describe outputs relationally, and `IsMovingPhantomMech A` means that $A(P)$ is a normalization-time output of $F_n$ for every profile, for some phantom family $F$.
-- source:
--   Cembrano, Freeman, Schmidt-Kraepelin, Utke, Social Welfare in Budget Aggregation, arXiv:2602.23027v2, §2, p. 5 (PDF p. 6)

import Mathlib
import Definitions.hex_98.hex_30.Def_BudgetWelfare_Model

namespace BudgetWelfare

/-- The **median** of a list with an odd number `2n + 1` of reals: its `(n+1)`-th smallest
element (§2, p. 5, PDF p. 6: "the median is well-defined since its input consists of an odd
number of values").

**Formalization Note** Entry `⌊len/2⌋` (0-based) of the nondecreasingly sorted list; for a list
of length `2n + 1` this is the `(n+1)`-th smallest value, counted with multiplicity. -/
noncomputable def med (l : List ℝ) : ℝ := (sortedVals l).getD (l.length / 2) 0

/-- A **phantom system** `F_n = {f_k | k = 0, …, n}` for `n` voters (§2, p. 5, PDF p. 6): `n + 1`
non-decreasing continuous functions `f_k : [0,1] → [0,1]` with `f_k(0) = 0`,
`f_k(1) ≥ 1 − k/n` (footnote 2, PDF p. 6) and `f_0(t) ≥ ⋯ ≥ f_n(t)` for all `t ∈ [0,1]`.

**Formalization Note** `f k t` is the position `f_k(t)`; only `k ≤ n` and `t ∈ [0,1]` matter. -/
def IsPhantomSystem (n : ℕ) (f : ℕ → ℝ → ℝ) : Prop :=
  (∀ k ≤ n, MonotoneOn (f k) (Set.Icc 0 1)) ∧
  (∀ k ≤ n, ContinuousOn (f k) (Set.Icc 0 1)) ∧
  (∀ k ≤ n, Set.MapsTo (f k) (Set.Icc 0 1) (Set.Icc 0 1)) ∧
  (∀ k ≤ n, f k 0 = 0) ∧
  (∀ k ≤ n, 1 - (k : ℝ) / n ≤ f k 1) ∧
  (∀ k < n, ∀ t ∈ Set.Icc (0 : ℝ) 1, f (k + 1) t ≤ f k t)

/-- A **family of phantom systems** `F = {F_n | n ∈ ℕ}` (§2, p. 5, PDF p. 6): `F n` is a phantom
system for every number of voters `n ≥ 1`.

**Formalization Note** `F n k t = f_k(t)` in `F_n`. The component `F 0` is never used. -/
def IsPhantomFamily (F : ℕ → ℕ → ℝ → ℝ) : Prop :=
  ∀ n, 1 ≤ n → IsPhantomSystem n (F n)

/-- `med(f_0(t), …, f_n(t), p_{1,j}, …, p_{n,j})`: the median on alternative `j` of the `n + 1`
phantoms of `f` at time `t` and the `n` votes (§2, p. 5, PDF p. 6). -/
noncomputable def phantomMedian {n m : ℕ} (f : ℕ → ℝ → ℝ) (P : Profile n m) (t : ℝ)
    (j : Fin m) : ℝ :=
  med ((List.range (n + 1)).map (fun k => f k t) ++ List.ofFn (fun i => vote P i j))

/-- `t` is a **time of normalization** of the phantom system `f` for `P` (§2, p. 5, PDF p. 6):
`t ∈ [0,1]` and `Σ_{j ∈ [m]} med(f_0(t), …, f_n(t), p_{1,j}, …, p_{n,j}) = 1`. -/
def IsNormalizationTime {n m : ℕ} (f : ℕ → ℝ → ℝ) (P : Profile n m) (t : ℝ) : Prop :=
  t ∈ Set.Icc (0 : ℝ) 1 ∧ ∑ j, phantomMedian f P t j = 1

/-- `a` is an **output of the moving-phantom rule** with phantom system `f` on `P`: for some time
of normalization `t⋆`, `a_j = med(f_0(t⋆), …, f_n(t⋆), p_{1,j}, …, p_{n,j})` for every `j`
(§2, p. 5, PDF p. 6). -/
def IsMPOutput {n m : ℕ} (f : ℕ → ℝ → ℝ) (P : Profile n m) (a : Fin m → ℝ) : Prop :=
  ∃ t, IsNormalizationTime f P t ∧ a = fun j => phantomMedian f P t j

open Classical in
/-- The **moving-phantom mechanism** `A^F` induced by a family `F` (§2, p. 5, PDF p. 6): on a
profile with `n` voters it returns the medians of the phantoms of `F_n` and the votes at a time
of normalization `t⋆`.

**Formalization Note** The paper cites Freeman et al. (2021) for the existence of a time of
normalization and the uniqueness of the induced allocation. Here `t⋆` is chosen by
`Classical.choose` among the times of normalization; if none existed, the output would be the
uniform vector `1/m` (this branch is never taken for a phantom family, by the cited existence
result, and no result of the mission relies on it). -/
noncomputable def movingPhantom (F : ℕ → ℕ → ℝ → ℝ) : Mechanism := fun {n m} P =>
  if h : ∃ t, IsNormalizationTime (F n) P t then
    fun j => phantomMedian (F n) P (Classical.choose h) j
  else fun _ => 1 / (m : ℝ)

/-- `A` is **induced** by the family `F`: on every profile with `n ≥ 1` voters and `m ≥ 2`
alternatives, `A(P)` is the moving-phantom output of `F_n` at a time of normalization. -/
def InducedBy (A : Mechanism) (F : ℕ → ℕ → ℝ → ℝ) : Prop :=
  ∀ (n m : ℕ), 1 ≤ n → 2 ≤ m → ∀ P : Profile n m, IsMPOutput (F n) P (A P)

/-- `A` is a **moving-phantom mechanism** (§2, p. 5, PDF p. 6; Theorem 3, Lemma 5, Proposition 7):
`A = A^F` for some family of phantom systems `F`, i.e. `A` is induced by a phantom family. -/
def IsMovingPhantomMech (A : Mechanism) : Prop :=
  ∃ F, IsPhantomFamily F ∧ InducedBy A F

end BudgetWelfare


