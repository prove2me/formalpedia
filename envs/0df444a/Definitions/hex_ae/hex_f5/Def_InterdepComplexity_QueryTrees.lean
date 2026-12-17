-- Prove2me | Definitions.hex_ae.hex_f5.Def_InterdepComplexity_QueryTrees
-- name    : InterdepComplexity_QueryTrees
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T21:15:47.283498+00:00
-- url     : https://prove2.me/theorems/aef54f4a-393c-5ca2-b6a5-c4cb977abd87
-- title:
--   Oracle query algorithms (decision trees) and correct answers at a profile
-- statement:
--   A **query algorithm** is a decision tree: an internal node queries one oracle entry $v_i(s)$ (or $c_i(s)$) and branches arbitrarily on the rational answer; a leaf returns an answer. Its cost on an oracle is the number of queries on its path. `NeedsQueries Fam Correct B`: every tree correct on all tables of `Fam` makes at least $B$ queries on some table of `Fam`. Correct answers at $\bar s$: `DetAnswerOK` (agent selected at $\bar s$ by some $x\in TD(\sigma)$ with $R(\rho,x)\le\gamma$), `ValAnswerOK`/`CstAnswerOK` ($x(\bar s)$ for some $x\in T(\sigma)$ with $R_V\le\gamma$ / $R_C\le\gamma$). `valueFamily P` (`costFamily P`): positive rational value (cost) tables with property $P$ and $R^*_D\le1$.
-- source:
--   Loiseau, Mauras and Xu, Complexity of Auctions with Interdependence, arXiv:2603.18668v1, Section 2.3 (query complexity), p. 8; Section 5.3, pp. 29–30

import Mathlib
import Definitions.hex_cf.hex_11.Def_InterdepComplexity_Model
import Definitions.hex_cf.hex_88.Def_InterdepComplexity_Ratios

namespace InterdepComplexity

/-!
# Oracle query algorithms (deterministic adaptive decision trees)

Loiseau, Mauras and Xu, *Complexity of Auctions with Interdependence*, arXiv:2603.18668v1,
Section 2.3, "Query complexity" (p. 8, PDF 9) and Section 5.3 (pp. 29–30, PDF 30–31): "the
algorithm has oracle access to the value and cost functions, and can perform arbitrarily many
arithmetic operations. We measure the query complexity as the number of queries".

**Formalization Note.**
* A query algorithm is a decision tree (`QueryTree`): an internal node queries one oracle entry
  `(i, s)`, i.e. `v_i(s)` (or `c_i(s)`), and continues with an arbitrary function of the answer
  (all computation is free; this contains the algebraic decision trees of [Ben83]); a leaf
  returns an answer. The oracle of a table `v` is `oracleOf v (i, s) = v i s`.
* `numQueries O T` is the number of queries on the path of `T` when the oracle is `O`.
* `NeedsQueries Fam Correct B`: every tree that answers correctly (`Correct v (answer)`) on every
  table `v ∈ Fam` makes at least `B` queries on some table of `Fam` (for every algorithm there is
  a hard instance).
* Correct answers at a fixed profile `s̄` (the query problems of Table 2, one query):
  `DetAnswerOK ρ σ γ s̄ i` (agent `i` is selected at `s̄` by some `x ∈ TD(σ)` with
  `R(ρ, x) ≤ γ`), `ValAnswerOK` / `CstAnswerOK` (the vector `p` is `x(s̄)` for some `x ∈ T(σ)`
  with `R_V(ρ, x) ≤ γ` / `R_C(ρ, x) ≤ γ`). An algorithm answering the query problem consistently
  at every profile in particular answers correctly at `s̄`, so a lower bound against every
  algorithm that is correct at `s̄` is a lower bound for the query problem.
* `valueFamily P` is the set of rational value tables `v > 0` satisfying the property `P` (e.g.
  non-decreasing) whose deterministic optimal ratio is at most `1` (a deterministic allocation
  rule of ratio `1` exists); `costFamily P` likewise for cost tables.
-/

/-- A deterministic adaptive query algorithm with queries `Q`, rational oracle answers and
results `R`. -/
inductive QueryTree (Q R : Type) where
  | leaf : R → QueryTree Q R
  | query : Q → (ℚ → QueryTree Q R) → QueryTree Q R

/-- The result of the query algorithm `T` run against the oracle `O`. -/
def QueryTree.eval {Q R : Type} (O : Q → ℚ) : QueryTree Q R → R
  | .leaf r => r
  | .query q next => (next (O q)).eval O

/-- The number of oracle queries made by `T` against the oracle `O`. -/
def QueryTree.numQueries {Q R : Type} (O : Q → ℚ) : QueryTree Q R → ℕ
  | .leaf _ => 0
  | .query q next => (next (O q)).numQueries O + 1

/-- The oracle of a value (or cost) table: query `(i, s)` returns `v_i(s)`. -/
def oracleOf {n k : ℕ} (v : Fin n → Profile n k → ℚ) : Fin n × Profile n k → ℚ :=
  fun q => v q.1 q.2

/-- Every query algorithm that answers correctly on all tables of `Fam` makes at least `B`
queries on some table of `Fam`. -/
def NeedsQueries {n k : ℕ} {R : Type} (Fam : Set (Fin n → Profile n k → ℚ))
    (Correct : (Fin n → Profile n k → ℚ) → R → Prop) (B : ℝ) : Prop :=
  ∀ T : QueryTree (Fin n × Profile n k) R,
    (∀ v ∈ Fam, Correct v (T.eval (oracleOf v))) →
      ∃ v ∈ Fam, B ≤ (T.numQueries (oracleOf v) : ℝ)

/-- `Det_γ` at `s̄`: agent `i` is selected at `s̄` by some `x ∈ TD(σ)` with `R(ρ, x) ≤ γ`. -/
def DetAnswerOK {n k : ℕ} (ρ : Fin n → Profile n k → ℝ) (σ : SignalOrders n k) (γ : ℝ)
    (sbar : Profile n k) (i : Fin n) : Prop :=
  ∃ x ∈ detTruthful σ, ratioD ρ x ≤ γ ∧ x i sbar = 1

/-- `Val_γ` at `s̄`: `p = x(s̄)` for some `x ∈ T(σ)` with `R_V(ρ, x) ≤ γ`. -/
def ValAnswerOK {n k : ℕ} (ρ : Fin n → Profile n k → ℝ) (σ : SignalOrders n k) (γ : ℝ)
    (sbar : Profile n k) (p : Fin n → ℚ) : Prop :=
  ∃ x ∈ truthfulPolytope σ, ratioV ρ x ≤ γ ∧ ∀ i, x i sbar = p i

/-- `Cst_γ` at `s̄`: `p = x(s̄)` for some `x ∈ T(σ)` with `R_C(ρ, x) ≤ γ`. -/
def CstAnswerOK {n k : ℕ} (ρ : Fin n → Profile n k → ℝ) (σ : SignalOrders n k) (γ : ℝ)
    (sbar : Profile n k) (p : Fin n → ℚ) : Prop :=
  ∃ x ∈ truthfulPolytope σ, ratioC ρ x ≤ γ ∧ ∀ i, x i sbar = p i

/-- A rational table read as real numbers. -/
def toReal {n k : ℕ} (v : Fin n → Profile n k → ℚ) : Fin n → Profile n k → ℝ :=
  fun i s => (v i s : ℝ)

/-- Positive rational value tables with property `P` and a deterministic rule of ratio `1`. -/
def valueFamily {n k : ℕ} (P : (Fin n → Profile n k → ℝ) → Prop) :
    Set (Fin n → Profile n k → ℚ) :=
  {v | (∀ i s, 0 < v i s) ∧ P (toReal v) ∧
    optD (valueRatios (toReal v)) (valueOrders (toReal v)) ≤ 1}

/-- Positive rational cost tables with property `P` and a deterministic rule of ratio `1`. -/
def costFamily {n k : ℕ} (P : (Fin n → Profile n k → ℝ) → Prop) :
    Set (Fin n → Profile n k → ℚ) :=
  {c | (∀ i s, 0 < c i s) ∧ P (toReal c) ∧
    optD (costRatios (toReal c)) (costOrders (toReal c)) ≤ 1}

end InterdepComplexity


