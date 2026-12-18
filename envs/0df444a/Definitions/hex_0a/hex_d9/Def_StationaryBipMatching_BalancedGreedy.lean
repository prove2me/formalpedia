-- Prove2me | Definitions.hex_0a.hex_d9.Def_StationaryBipMatching_BalancedGreedy
-- name    : StationaryBipMatching_BalancedGreedy
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-18T04:40:09.282004+00:00
-- url     : https://prove2.me/theorems/0ad9fe0c-114b-5d19-a614-ea78fcbb65af
-- title:
--   Balanced Greedy (Algorithm 2) and its comparison chain
-- statement:
--   This file defines Balanced Greedy (Algorithm 2 of the source) as an explicit online rule, together with the comparison chain used to analyse it.
--
--   **Balanced Greedy.** Fix a set $E \subseteq I \times J$ of kept edges. Every available offline node carries a persistent uniform coin $u$. The node is $\mathrm{TOP}$ if $u < 1/2$ and $\mathrm{BOT}$ otherwise. When an online node of type $j$ arrives, it is matched to the first listed available node of a type $i$ with $(i,j) \in E$ that is $\mathrm{TOP}$. If there is no such node, it is matched to the first such node that is $\mathrm{BOT}$. If there is none of either, it is not matched.
--
--   **Instance Transformation.** Let $x$ be a (TLPon) solution and $\varepsilon, \varepsilon' > 0$. The reference reward $r_j$ of an online type $j$ is the least candidate $r \in \{0\} \cup \{r_{i,j}\}_i$ that satisfies both conditions of Definition 3.4:
--   $$\mathrm{LP\text{-}Gain}_j^{[r, r(1+\varepsilon)]} \ge (1-\varepsilon)\,\mathrm{LP\text{-}Gain}_j \quad\text{and}\quad \sum_{i:\ r_{i,j} \in [r, r(1+\varepsilon)],\ p_{i,j} \ge 1-\varepsilon'} \frac{x_{i,j}}{\gamma_j} \ge 1 - 2\varepsilon'.$$
--   Set $r^\star_j = r_j$ when such a candidate exists, and $r^\star_j = 0$ otherwise. An edge $(i,j)$ is kept when $r_{i,j} \in [r_j, r_j(1+\varepsilon)]$ and $p_{i,j} \ge 1 - \varepsilon'$. The rule $\mathtt{bgRule}\ x\ \varepsilon\ \varepsilon'$ is Balanced Greedy on the kept edges.
--
--   **Comparison chain.** Its state consists of a $\mathrm{TOP}$ queue length $t_i$ for each offline type $i$, and $n+1$ $\mathrm{BOT}$ sub-queue lengths $b_{i,s}$ for $s = 0, \dots, n$. A $\mathrm{BOT}$ node with coin $u$ goes to sub-queue $\min(n, \lfloor (2u-1)(n+1) \rfloor)$. The transition rates are:
--   1. $\mathrm{TOP}$ queue $i$ receives arrivals at rate $\lambda_i/2$, and each of its nodes leaves at rate $\mu_i + \Gamma_i$, where $\Gamma_i = \sum_{j : (i,j) \in E} \gamma_j$.
--   2. Each $\mathrm{BOT}$ sub-queue $(i,s)$ receives arrivals at rate $\lambda_i / (2(n+1))$. Each of its nodes abandons at rate $\mu_i$. When the sub-queue is non-empty, it also loses one node at the extra rate $\sum_{j : (i,j) \in E} \gamma_j\, \mathrm{TE}_j$, where $\mathrm{TE}_j = 1$ if every kept $\mathrm{TOP}$ neighbour queue of $j$ is empty, and $0$ otherwise.
--
--   $\mathtt{cmpGen}$ is the generator of this chain applied to a test function $W$. $\mathtt{cmpAvail}$ is the weighted availability $\sum_j w_j \mathbf 1[\text{some kept neighbour queue of } j \text{ is non-empty}]$.
--
--   The comparison chain removes nodes at least as fast as the real system does under Balanced Greedy. For that reason, generator inequalities for monotone test functions transfer from the chain to the real system.
-- source:
--   AmaniHamedani, Aouad, Pollner, Saberi, Improved Approximations for Stationary Bipartite Matching, arXiv:2411.08218v1, Algorithm 2 (p. 13), Instance Transformation (p. 12), Definition 3.4 (p. 11), Section 3.2

import Definitions.hex_c5.hex_8f.Def_StationaryBipMatching_OnlineRule

/-!
# Balanced Greedy (Algorithm 2) as an explicit online rule, and its comparison chain

AmaniHamedani, Aouad, Pollner and Saberi, arXiv:2411.08218v1: Instance Transformation (Step 1:
removal of easy online types and unimportant edges; Step 2: a fair coin per offline node, `TOP`
if it shows `< 1/2`), p. 12, and Algorithm 2 (Balanced Greedy), p. 13; Definition 3.4 (ε-hard),
p. 11; Definition 3.9 (weakly correlated Markov chains), p. 15.

* `bgCands`: the reference rewards `r_j` admitted by Definition 3.4 among the finitely many
  candidates `{0} ∪ {r_{i,j}}` (raising `r_j` to the least reward of its band keeps both
  conditions, so `j` is ε-hard iff this set is nonempty); `rStar` is its least element (`0` if
  `j` is not hard). `bgKept i j`: edge `(i,j)` survives Step 1 (`j` hard, `r_{i,j}` in the band
  `[r_j, (1+ε) r_j]`, `p_{i,j} ≥ 1 − ε'`).
* `greedyTopBot E`: Algorithm 2 for a set of kept edges `E`: the first listed available node of
  a kept type whose per-node coin is `< 1/2` (`TOP`), else the first listed one of a kept type
  with coin `≥ 1/2` (`BOT`), else none ("arbitrarily" = first in arrival order).
* `cmpGen`: the generator of the comparison chain used in the analysis: `TOP` queues are
  independent immigration–death chains (birth `λ_i/2`, per-node death `μ_i + Γ_i`), each `BOT`
  queue is split into `n+1` sub-queues (birth `λ_i/(2(n+1))` each) that abandon at `μ_i` per node
  and are depleted one node at a time at rate `Σ_{k∈N_i} γ_k TE_k` while non-empty.
-/

open MeasureTheory
open scoped Classical

namespace StationaryBipMatching

open DynStochMatching.Reward

variable {m k : ℕ}

/-- Algorithm 2 (Balanced Greedy, p. 13) for kept edges `E`: the per-node coin `u r` of the
`r`-th listed node decides `TOP` (`< 1/2`) or `BOT`; match the first kept `TOP` node, else the
first kept `BOT` node, else nobody. -/
noncomputable def greedyTopBot (E : Fin m → Fin k → Prop) : Rule m k :=
  fun j L u =>
    match (List.finRange L.length).find? (fun r => decide (E (L.get r).2 j ∧ u r < 1 / 2)) with
    | some r => some (L.get r).1
    | none =>
      ((List.finRange L.length).find? (fun r => decide (E (L.get r).2 j ∧ 1 / 2 ≤ u r))).map
        (fun r => (L.get r).1)

namespace Market

variable (M : Market m k)

/-- The admissible reference rewards of Definition 3.4 among the candidates `{0} ∪ {r_{i,j}}`. -/
noncomputable def bgCands (x : LPSol m k) (ε ε' : ℝ) (j : Fin k) : Finset ℝ :=
  (insert 0 (Finset.univ.image (fun i => M.reward i j))).filter fun r =>
    M.lpGainBand x j r (r * (1 + ε)) ≥ (1 - ε) * M.lpGainSet x {j} ∧
    ∑ i ∈ Finset.univ.filter (fun i => r ≤ M.reward i j ∧ M.reward i j ≤ r * (1 + ε) ∧
        1 - ε' ≤ M.pOn x i j), x.edge i j / M.onRate j ≥ 1 - 2 * ε'

/-- The reference reward `r_j` of a hard online type (the least admissible candidate). -/
noncomputable def bgRef (x : LPSol m k) (ε ε' : ℝ) (j : Fin k) : Option ℝ :=
  if h : (M.bgCands x ε ε' j).Nonempty then some ((M.bgCands x ε ε' j).min' h) else none

/-- `r_j` for hard `j`, `0` otherwise. -/
noncomputable def rStar (x : LPSol m k) (ε ε' : ℝ) (j : Fin k) : ℝ :=
  (M.bgRef x ε ε' j).getD 0

/-- Edge `(i,j)` survives Step 1 of Instance Transformation (p. 12). -/
def bgKept (x : LPSol m k) (ε ε' : ℝ) (i : Fin m) (j : Fin k) : Prop :=
  ∃ r, M.bgRef x ε ε' j = some r ∧ r ≤ M.reward i j ∧ M.reward i j ≤ r * (1 + ε) ∧
    1 - ε' ≤ M.pOn x i j

/-- Algorithm 2 (Balanced Greedy) run with the (TLPon) solution `x` and parameters `ε, ε'`. -/
noncomputable def bgRule (x : LPSol m k) (ε ε' : ℝ) : Rule m k :=
  greedyTopBot (M.bgKept x ε ε')

end Market

/-- States of the comparison chain: `TOP` queue lengths and the `n+1` `BOT` sub-queue lengths of
every offline type. -/
abbrev CmpState (m n : ℕ) := (Fin m → ℕ) × (Fin m → Fin (n + 1) → ℕ)

/-- The `BOT` sub-queue of a node whose coin is `u ≥ 1/2`: `⌊(2u − 1)(n+1)⌋`, capped at `n`. -/
noncomputable def botLabel (n : ℕ) (u : ℝ) : Fin (n + 1) :=
  ⟨min n ⌊(2 * u - 1) * (n + 1)⌋₊, Nat.lt_succ_of_le (min_le_left _ _)⟩

/-- `Γ_i = Σ_{j : E i j} γ_j`. -/
noncomputable def cmpGamma (gam : Fin k → ℝ) (E : Fin m → Fin k → Prop) (i : Fin m) : ℝ :=
  ∑ j ∈ Finset.univ.filter (fun j => E i j), gam j

/-- `TE_j = 1` iff every kept `TOP` neighbour queue of `j` is empty. -/
noncomputable def cmpTE (E : Fin m → Fin k → Prop) (t : Fin m → ℕ) (j : Fin k) : ℝ :=
  if ∀ i, E i j → t i = 0 then 1 else 0

/-- The depletion rate `Σ_{j : E i j} γ_j TE_j` of a non-empty `BOT` sub-queue of type `i`. -/
noncomputable def cmpDepl (gam : Fin k → ℝ) (E : Fin m → Fin k → Prop) (t : Fin m → ℕ)
    (i : Fin m) : ℝ :=
  ∑ j ∈ Finset.univ.filter (fun j => E i j), gam j * cmpTE E t j

/-- The generator of the comparison chain applied to `W` at state `y`. -/
noncomputable def cmpGen (lam mu : Fin m → ℝ) (gam : Fin k → ℝ) (E : Fin m → Fin k → Prop)
    (n : ℕ) (W : CmpState m n → ℝ) (y : CmpState m n) : ℝ :=
  ∑ i, (lam i / 2 * (W (Function.update y.1 i (y.1 i + 1), y.2) - W y) +
      (y.1 i : ℝ) * (mu i + cmpGamma gam E i) * (W (Function.update y.1 i (y.1 i - 1), y.2) - W y) +
      ∑ s : Fin (n + 1),
        (lam i / (2 * (n + 1)) *
            (W (y.1, Function.update y.2 i (Function.update (y.2 i) s (y.2 i s + 1))) - W y) +
          ((y.2 i s : ℝ) * mu i + (if 0 < y.2 i s then cmpDepl gam E y.1 i else 0)) *
            (W (y.1, Function.update y.2 i (Function.update (y.2 i) s (y.2 i s - 1))) - W y)))

/-- The weighted availability `Σ_j w_j 1[some kept neighbour queue of j is non-empty]`. -/
noncomputable def cmpAvail (w : Fin k → ℝ) (E : Fin m → Fin k → Prop) {n : ℕ}
    (y : CmpState m n) : ℝ :=
  ∑ j, w j * (if ∃ i, E i j ∧ (0 < y.1 i ∨ ∃ s, 0 < y.2 i s) then 1 else 0)

end StationaryBipMatching


