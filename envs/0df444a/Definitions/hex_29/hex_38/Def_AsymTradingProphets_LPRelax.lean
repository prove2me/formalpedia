-- Prove2me | Definitions.hex_29.hex_38.Def_AsymTradingProphets_LPRelax
-- name    : AsymTradingProphets_LPRelax
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T20:49:38.342101+00:00
-- url     : https://prove2.me/theorems/29389b43-21e9-5e01-8cba-2b07fc4f36a7
-- title:
--   Section 2 — Bernoulli Assumption, LPRelax, q^b_i, q^s_i, LP(x), m-trades solutions and decompositions (Definition 2.2)
-- statement:
--   Under the Bernoulli Assumption request $t\in[T]$ is $(b_t,s_t)$ with probability $p_t$ and $(+\infty,0)$ otherwise, and request $0$ is the deterministic $(0,0)$ with $p_0=1$, standing for the initial copy ($B=B_0=1$). LPRelax has variables $x_{i,j}\ge0$ for $0\le i<j\le T$, constraints (1) $q^s_i(x)+q^b_i(x)\le p_i$ for $i\in\{0\}\cup[T]$ with $q^b_i=\sum_{j>i}x_{i,j}$, $q^s_i=\sum_{j<i}x_{j,i}$, and (2) $\sum_{i<t}\sum_{j\ge t}x_{i,j}\le1$ for $t\in[T]$, and objective $\mathrm{LP}(x)=\sum_{i<j}x_{i,j}(s_j-b_i)$. Definition 2.2: a feasible $x$ is an $m$-trades solution for $[\ell,r]\subseteq[1,T]$ ($m\ge1$) if every positive $x_{i,j}$ has $\ell\le i<j\le r$ and $\sum_{\ell\le i<j\le r}x_{i,j}\le m$; it admits an $m$-trades decomposition if there are disjoint intervals whose induced solutions are $m$-trades solutions and every positive $x_{i,j}$ has $i,j$ in one interval.
--
--   **Formalization Note.** LP indices $\{0\}\cup[T]$ are `Fin (T+1)`; entries $x_{i,j}$ with $j\le i$ are required to be $0$. The Bernoulli prices are real (the LP objective is real-valued).
-- source:
--   arXiv:2607.01516v1, Section 2, p. 6 (Bernoulli Assumption), p. 7 (LPRelax, (1)-(3)), p. 8 ((4), Definition 2.2)

import Mathlib
import Definitions.hex_5b.hex_45.Def_AsymTradingProphets_Model

set_option autoImplicit false

open MeasureTheory
open Classical

namespace AsymTradingProphets

/-! Section 2 of arXiv:2607.01516v1 (pp. 6-9): the unit-capacity setting under the Bernoulli
Assumption, the linear program `LPRelax`, `q^b_i`, `q^s_i`, `LP(x)` and Definition 2.2. -/

/-- The data of the Bernoulli Assumption (p. 6) for `T` requests, indexed by `{0} ∪ [T]`
(`Fin (T + 1)`): request `t ∈ [T]` is the tuple `(b t, s t)` with probability `p t` and `(+∞, 0)`
otherwise; request `0` is the deterministic tuple `(0, 0)` with `p 0 = 1`, which represents the
one initial copy (`B = B0 = 1`). The prices of the Bernoulli tuples are real numbers (the
objective of `LPRelax` is real-valued). -/
structure BernoulliData (T : ℕ) where
  /-- `p_t ∈ [0, 1]` -/
  p : Fin (T + 1) → unitInterval
  /-- buying prices `b_t` -/
  b : Fin (T + 1) → ℝ
  /-- selling prices `s_t` -/
  s : Fin (T + 1) → ℝ
  p_zero : p 0 = 1
  b_zero : b 0 = 0
  s_zero : s 0 = 0

namespace BernoulliData

variable {T : ℕ}

/-- The unit-capacity ATP instance (`B = B0 = 1`) of the Bernoulli data: the paper's request
`t ∈ [T]` (Lean index `t - 1 : Fin T`) has the tuple `(b_t, s_t)` with probability `p_t` and
`(+∞, 0)` with probability `1 - p_t`. -/
noncomputable def toInstance (d : BernoulliData T) : Instance where
  T := T
  B := 1
  B0 := 1
  D := fun t => ⟨ProbabilityTheory.bernoulliMeasure ((d.b t.succ : WithTop ℝ), d.s t.succ)
      ((⊤ : WithTop ℝ), (0 : ℝ)) (d.p t.succ), inferInstance⟩
  one_le_B := le_rfl
  B0_le_B := le_rfl

end BernoulliData

/-- An assignment of the LP variables `x_{i,j}` (`0 ≤ i < j ≤ T`); entries with `j ≤ i` are
not variables and are required to vanish by `LPFeasible`. -/
abbrev LPVar (T : ℕ) := Fin (T + 1) → Fin (T + 1) → ℝ

/-- `q^b_i(x) = Σ_{j > i} x_{i,j}` (p. 7), the probability of buying from request `i`. -/
noncomputable def qb {T : ℕ} (x : LPVar T) (i : Fin (T + 1)) : ℝ :=
  ∑ j ∈ Finset.univ.filter (fun j => i < j), x i j

/-- `q^s_i(x) = Σ_{j < i} x_{j,i}` (p. 7), the probability of selling to request `i`. -/
noncomputable def qs {T : ℕ} (x : LPVar T) (i : Fin (T + 1)) : ℝ :=
  ∑ j ∈ Finset.univ.filter (fun j => j < i), x j i

/-- Feasibility for `LPRelax` (p. 7): `x_{i,j} ≥ 0`; constraint (1)
`Σ_{j<i} x_{j,i} + Σ_{j>i} x_{i,j} ≤ p_i` for `i ∈ {0} ∪ [T]`; constraint (2)
`Σ_{i<t} Σ_{j≥t} x_{i,j} ≤ 1` for `t ∈ [T]`; and (encoding) `x_{i,j} = 0` unless `i < j`. -/
def LPFeasible {T : ℕ} (d : BernoulliData T) (x : LPVar T) : Prop :=
  (∀ i j, 0 ≤ x i j) ∧ (∀ i j, j ≤ i → x i j = 0) ∧
    (∀ i, qs x i + qb x i ≤ (d.p i : ℝ)) ∧
    (∀ t : Fin (T + 1), 1 ≤ (t : ℕ) →
      ∑ i ∈ Finset.univ.filter (fun i => i < t), ∑ j ∈ Finset.univ.filter (fun j => t ≤ j), x i j ≤ 1)

/-- The objective `LP(x) = Σ_{0 ≤ i < j ≤ T} x_{i,j} (s_j - b_i)` of `LPRelax` (p. 7, (4)). -/
noncomputable def LPObj {T : ℕ} (d : BernoulliData T) (x : LPVar T) : ℝ :=
  ∑ i, ∑ j ∈ Finset.univ.filter (fun j => i < j), x i j * (d.s j - d.b i)

/-- `x` is an optimal solution of `LPRelax`. -/
def LPOptimal {T : ℕ} (d : BernoulliData T) (x : LPVar T) : Prop :=
  LPFeasible d x ∧ ∀ y, LPFeasible d y → LPObj d y ≤ LPObj d x

/-- `Σ_{i=l}^{r} q^b_i(x)` for natural numbers `l ≤ r ≤ T`. -/
noncomputable def qbSum {T : ℕ} (x : LPVar T) (l r : ℕ) : ℝ :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin (T + 1) => l ≤ (i : ℕ) ∧ (i : ℕ) ≤ r), qb x i

/-- `Σ_{i=l}^{r} q^s_i(x)` for natural numbers `l ≤ r ≤ T`. -/
noncomputable def qsSum {T : ℕ} (x : LPVar T) (l r : ℕ) : ℝ :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin (T + 1) => l ≤ (i : ℕ) ∧ (i : ℕ) ≤ r), qs x i

/-- Definition 2.2 (p. 8), first part: for a feasible `x`, an interval `[l, r] ⊆ [1, T]` and
`m ≥ 1`, `x` is an `m`-trades solution for `[l, r]` if (i) every `(i, j)` with `x_{i,j} > 0`
satisfies `l ≤ i < j ≤ r`, and (ii) `Σ_{l ≤ i < j ≤ r} x_{i,j} ≤ m`. -/
def IsMTradesSolution {T : ℕ} (d : BernoulliData T) (x : LPVar T) (l r : ℕ) (m : ℝ) : Prop :=
  LPFeasible d x ∧ 1 ≤ m ∧ 1 ≤ l ∧ l ≤ r ∧ r ≤ T ∧
    (∀ i j : Fin (T + 1), 0 < x i j → l ≤ (i : ℕ) ∧ i < j ∧ (j : ℕ) ≤ r) ∧
    ∑ i : Fin (T + 1), ∑ j ∈ Finset.univ.filter (fun j : Fin (T + 1) => l ≤ (i : ℕ) ∧ i < j ∧ (j : ℕ) ≤ r),
      x i j ≤ m

/-- The solution induced by `x` on `[l, r]`: `x_{i,j} · 1[i, j ∈ [l, r]]`. -/
def induced {T : ℕ} (x : LPVar T) (l r : ℕ) : LPVar T :=
  fun i j => if l ≤ (i : ℕ) ∧ (i : ℕ) ≤ r ∧ l ≤ (j : ℕ) ∧ (j : ℕ) ≤ r then x i j else 0

/-- Definition 2.2 (p. 8), second part: a feasible `x` admits an `m`-trades decomposition if
there are disjoint intervals `[l_1, r_1], …, [l_D, r_D]` such that (a) each induced solution is an
`m`-trades solution on its interval, and (b) for every `(i, j)` with `x_{i,j} > 0`, `i` and `j`
lie in the same interval. -/
def AdmitsMTradesDecomposition {T : ℕ} (d : BernoulliData T) (x : LPVar T) (m : ℝ) : Prop :=
  LPFeasible d x ∧ 1 ≤ m ∧ ∃ (D : ℕ) (l r : Fin D → ℕ),
    (∀ a c, a ≠ c → Disjoint (Finset.Icc (l a) (r a)) (Finset.Icc (l c) (r c))) ∧
    (∀ a, IsMTradesSolution d (induced x (l a) (r a)) (l a) (r a) m) ∧
    (∀ i j : Fin (T + 1), 0 < x i j → ∃ a, (i : ℕ) ∈ Finset.Icc (l a) (r a) ∧ (j : ℕ) ∈ Finset.Icc (l a) (r a))

end AsymTradingProphets


