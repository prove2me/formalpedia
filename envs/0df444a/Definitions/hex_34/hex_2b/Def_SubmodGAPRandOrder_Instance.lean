-- Prove2me | Definitions.hex_34.hex_2b.Def_SubmodGAPRandOrder_Instance
-- name    : SubmodGAPRandOrder_Instance
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T20:41:16.961803+00:00
-- url     : https://prove2.me/theorems/342b79f5-11ed-59ea-a615-9c1e8e52da83
-- title:
--   Submodular generalized assignment instances, problem (1), its optimum and relaxation (2)
-- statement:
--   An **instance** has items $[n]$ (`Fin n`) and agents $[m]$ (`Fin m`), a normalized monotone submodular objective $f$ on assignments (sets of item–agent pairs; `IsNMS`), costs $c_{i,j}$ and budgets $B_j$, with $B_j>0$ and $0\le c_{i,j}\le B_j$ (the paper's "without loss of generality" assumption; costs are non-negative as costs, which the proof of Lemma 3.3 uses through Markov's inequality).
--
--   - $f(A\mid B)=f(A\cup B)-f(B)$ is the marginal increase of a set $A$ over $B$.
--   - An assignment $S$ is **feasible for (1)** if (1a) every agent $j$ has load $\sum_{(i,j)\in S}c_{i,j}\le B_j$ and (1b) every item is assigned to at most one agent.
--   - $f(x^*(Q))$ is the largest value of a feasible assignment using only items of $Q$, and $f(x^*)=f(x^*([n]))$ is the optimum of (1); both are attained maxima (the empty assignment is feasible).
--   - A fractional assignment $x\in\mathbb R^{n\times m}$ is **feasible for (2) on $Q$** if $x\ge 0$, $x_{i,j}=0$ for $i\notin Q$, and (1a), (1b) hold; the optimum of (2) on $Q$ is the maximum of the multilinear extension $F$ of $f$ over these points.
-- source:
--   Klimm and Knaack, Submodular Welfare Maximization with Budget Constraints in the Random-Order Model, arXiv:2606.22520v1, Section 2.2, p. 6

import Mathlib
import Definitions.hex_dc.hex_e9.Def_ForestRoundingNSW_Rounding_SetFunctions

namespace SubmodGAPRandOrder

/-!
# The submodular generalized assignment problem (1), its optimum and the relaxation (2)

Klimm and Knaack, *Submodular Welfare Maximization with Budget Constraints in the Random-Order
Model*, arXiv:2606.22520v1, Section 2.2, p. 6.

**Formalization Note.**
* Items are `Fin n` (the paper's `[n]`), agents are `Fin m`. A binary assignment
  `x ∈ {0,1}^{n×m}` is identified with the set of pairs `(i, j)` with `x_{i,j} = 1`, a
  `Finset (Fin n × Fin m)`; the objective is a set function `f : Finset (Fin n × Fin m) → ℝ`.
* `f` is normalized, monotone and submodular: the published
  `ForestRoundingNSW.Rounding.IsNMS` (`f ∅ = 0`, `S ⊆ T → f S ≤ f T`, and
  `f (S ∪ T) + f (S ∩ T) ≤ f S + f T`), which is exactly Section 2.1's three conditions.
* Standing assumptions of Section 2.2 carried by every instance: budgets `B_j > 0`
  (`B_j ∈ ℝ_{>0}`, p. 6) and `c_{i,j} ≤ B_j` ("without loss of generality", p. 6). Costs are
  non-negative, `c_{i,j} ≥ 0`: the paper calls them costs and applies Markov's inequality to
  sums of them (proof of Lemma 3.3, p. 9); this is the source-backed boundary convention.
* `setMarginal f A B = f(A | B) = f(A ∪ B) − f(B)` (p. 5).
* `load I S j = ∑_{(i,j) ∈ S} c_{i,j}` is the left-hand side of (1a) for agent `j`.
* `optOn I Q = f(x*(Q))` is the optimum of (1) over the binary assignments that assign only items
  of `Q` (the paper's `x*(Q_ℓ)`, p. 7 and p. 11); `opt I = f(x*)` is the optimum of (1)
  (`Q = [n]`). It is a `Finset.sup'` over the finitely many feasible assignments, nonempty because
  the empty assignment is feasible (`B_j > 0`), so it is attained.
* A fractional assignment `x ∈ ℝ^{n×m}` is a function `Fin n × Fin m → ℝ`. `FracFeasibleOn I Q x`
  is feasibility for the relaxation (2) restricted to the items `Q`: `x ≥ 0`, `x_{i,j} = 0` for
  `i ∉ Q`, (1a) and (1b). `relaxOptOn I Q` is the optimum of (2) on `Q` (a supremum over a
  nonempty set, `x = 0`, on which the multilinear extension is bounded since such `x` lie in
  `[0,1]^{n×m}`), with the published multilinear extension `NonmonotoneSubmod.Shared.F`.
-/

/-- The marginal increase `f(A | B) = f(A ∪ B) − f(B)` of the set `A` with respect to `B`
(arXiv:2606.22520v1, Section 2.1, p. 5). -/
def setMarginal {α : Type} [DecidableEq α] (f : Finset α → ℝ) (A B : Finset α) : ℝ :=
  f (A ∪ B) - f B

/-- An instance of the submodular generalized assignment problem (arXiv:2606.22520v1,
Section 2.2, p. 6) with `n` items and `m` agents: a normalized monotone submodular objective
`f`, costs `c i j` and budgets `B j`, with `B_j > 0`, `0 ≤ c_{i,j} ≤ B_j`. -/
structure Instance (n m : ℕ) where
  /-- The objective `f : {0,1}^{n×m} → ℝ`, as a set function on item–agent pairs. -/
  f : Finset (Fin n × Fin m) → ℝ
  /-- The cost `c_{i,j}` of item `i` for agent `j`. -/
  c : Fin n → Fin m → ℝ
  /-- The budget `B_j` of agent `j`. -/
  B : Fin m → ℝ
  /-- `f` is normalized, monotone and submodular (p. 6). -/
  f_nms : ForestRoundingNSW.Rounding.IsNMS f
  /-- `B_j ∈ ℝ_{>0}` (p. 6). -/
  B_pos : ∀ j, 0 < B j
  /-- Costs are non-negative (implicit in the paper; Markov's inequality, p. 9). -/
  c_nonneg : ∀ i j, 0 ≤ c i j
  /-- `c_{i,j} ≤ B_j`, assumed without loss of generality (p. 6). -/
  c_le_B : ∀ i j, c i j ≤ B j

namespace Instance

variable {n m : ℕ}

/-- The total cost `∑_i c_{i,j} x_{i,j}` that the assignment `S` puts on agent `j`. -/
def load (I : Instance n m) (S : Finset (Fin n × Fin m)) (j : Fin m) : ℝ :=
  ∑ p ∈ S.filter (fun p => p.2 = j), I.c p.1 j

/-- Feasibility for (1): (1a) every agent's load is at most its budget and (1b) every item is
assigned to at most one agent ((1c) holds since `S` is a set of pairs). -/
def Feasible (I : Instance n m) (S : Finset (Fin n × Fin m)) : Prop :=
  (∀ j, I.load S j ≤ I.B j) ∧ (∀ i, (S.filter (fun p => p.1 = i)).card ≤ 1)

/-- A binary assignment of the items of `Q` only, feasible for (1). -/
def FeasibleOn (I : Instance n m) (Q : Finset (Fin n)) (S : Finset (Fin n × Fin m)) : Prop :=
  I.Feasible S ∧ ∀ p ∈ S, p.1 ∈ Q

/-- The empty assignment is feasible on every item set. -/
theorem feasibleOn_empty (I : Instance n m) (Q : Finset (Fin n)) : I.FeasibleOn Q ∅ := by
  refine ⟨⟨fun j => ?_, fun i => by simp⟩, by simp⟩
  simp only [load, Finset.filter_empty, Finset.sum_empty]
  exact (I.B_pos j).le

open Classical in
/-- `f(x*(Q))`: the optimal value of (1) when only the items of `Q` may be assigned. -/
noncomputable def optOn (I : Instance n m) (Q : Finset (Fin n)) : ℝ :=
  (Finset.univ.filter (fun S => I.FeasibleOn Q S)).sup'
    ⟨∅, by simpa using I.feasibleOn_empty Q⟩ I.f

/-- `f(x*)`: the optimal value of (1) (all items available). -/
noncomputable def opt (I : Instance n m) : ℝ :=
  I.optOn Finset.univ

/-- A fractional assignment feasible for the relaxation (2) of the items `Q`: non-negative,
zero outside `Q`, and satisfying (1a) and (1b). -/
def FracFeasibleOn (I : Instance n m) (Q : Finset (Fin n)) (x : Fin n × Fin m → ℝ) : Prop :=
  (∀ p, 0 ≤ x p) ∧ (∀ p, p.1 ∉ Q → x p = 0) ∧
    (∀ j, ∑ i, I.c i j * x (i, j) ≤ I.B j) ∧ (∀ i, ∑ j, x (i, j) ≤ 1)

/-- The optimum `max { F(x) : x feasible for (2) on Q }` of the relaxation (2) restricted to the
items `Q`, with `F` the multilinear extension of `f`. -/
noncomputable def relaxOptOn (I : Instance n m) (Q : Finset (Fin n)) : ℝ :=
  sSup ((fun x => NonmonotoneSubmod.Shared.F I.f x) '' {x | I.FracFeasibleOn Q x})

end Instance

end SubmodGAPRandOrder


