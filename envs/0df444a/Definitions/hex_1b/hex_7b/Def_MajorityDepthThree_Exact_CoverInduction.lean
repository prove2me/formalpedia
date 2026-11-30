-- Prove2me | Definitions.hex_1b.hex_7b.Def_MajorityDepthThree_Exact_CoverInduction
-- name    : MajorityDepthThree_Exact_CoverInduction
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-27T20:56:50.476107+00:00
-- url     : https://prove2.me/theorems/1b7b29c7-eef2-4d1e-95cb-28445d779f34
-- title:
--   Budgets and induction hypothesis for the covering bound (Theorem 5.15)
-- statement:
--   Vocabulary for the inductive proof of Theorem 5.15 (simultaneous covering bounds for monotone 3-CNFs).
--
--   1. **Covering budget.** For an integer $k\ge0$ put $b(k)=c_0=1$ if $k=0$, $b(1)=c_1=\frac1{2-q}$, $b(2)=c_2=c_1^2$ and $b(k)=c_3=r$ for $k\ge3$, where $p=\sqrt{3/2}$, $r=p/2$, $q=1/p$. Theorem 5.15 asserts $C_F\le b(k)\,p^{n}$ for a monotone 3-CNF $F$ on $n$ variables with $k$ distinct 2-clauses.
--
--   2. **Isolated-variable factor.** $\beta=\frac{1+q}{2}$; an isolated variable multiplies the normalised covering cost by at most $\beta$ (Section 5.4).
--
--   3. **Induction hypothesis.** $\mathrm{IH}(n)$ states that for every finite ground set $V$ of size less than $n$ and every valid monotone CNF $F$ of width at most three on $V$,
--   $$C_{\mathcal T(F)}(r,q)\le b(\#\{\text{2-clauses of }F\})\,p^{|V|}.$$
--
--   4. **Reduced formulas.** A monotone CNF is *reduced* when each clause has at least two variables and no clause's variable set is contained in the variable set of a different clause.
--
--   **Formalization Note** Clauses are pairs (positive set, negative set); for monotone formulas the negative set is empty, so a clause is determined by its positive set.
-- source:
--   Gurumukhani, Kleber, Paturi, Rosin, Saks, Talebanfard, The Exact Complexity of Majority in Depth-Three Circuits with Bottom Fan-in Three, STOC 2027 submission #677, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/677.pdf, pp.15-18, Theorem 5.15, constants c_0..c_3, Section 5.4 (beta), Section 5.7

import Definitions.hex_12.hex_08.Def_MajorityDepthThree_Exact_Restrictions

set_option autoImplicit false

namespace MajorityDepthThree.Exact

/-- The bound of Theorem 5.15 indexed by the number of 2-clauses:
`c₀, c₁, c₂` for `0, 1, 2` two-clauses and `c₃` for three or more. -/
noncomputable def coverBudget (k : ℕ) : ℝ :=
  if k = 0 then c₀ else if k = 1 then c₁ else if k = 2 then c₂ else c₃

/-- The isolated-variable factor `β = (1 + q) / 2`. -/
noncomputable def isoFactor : ℝ := (1 + q) / 2

/-- Induction hypothesis of Theorem 5.15 on ground sets of size `< n`. -/
def CoverIH (α : Type) [DecidableEq α] (n : ℕ) : Prop :=
  ∀ (V : Finset α) (F : CNF α), V.card < n → ValidCNF V F → Monotone F → Width 3 F →
    coverValue (transversals V F) r q ≤ coverBudget (twoClauseCount F) * p ^ V.card

/-- A monotone CNF is reduced when every clause has at least two variables and no clause's
variable set contains another clause's variable set. -/
def Reduced {α : Type} [DecidableEq α] (F : CNF α) : Prop :=
  (∀ c ∈ F, 2 ≤ c.1.card) ∧ ∀ c ∈ F, ∀ c' ∈ F, c'.1 ⊆ c.1 → c' = c

/-- The positive restriction setting every variable of `U ⊆ V` to one. -/
def setTrue {α : Type} [DecidableEq α] (V U : Finset α) (h : U ⊆ V) : Restriction V where
  pos := U
  neg := ∅
  pos_sub := h
  neg_sub := Finset.empty_subset _
  disjoint := Finset.disjoint_empty_right _
  extra := ∅
  extra_valid := by intro c hc; simp at hc

end MajorityDepthThree.Exact


