-- Prove2me | Definitions.hex_f6.hex_ff.Def_SparseWinLose_Polymatrix
-- name    : SparseWinLose_Polymatrix
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T19:27:32.230208+00:00
-- url     : https://prove2.me/theorems/f6ff41dd-a333-5918-895b-4fb9d0d4694b
-- title:
--   Two-action polymatrix games, their $\varepsilon$-WSNE, and the restricted class of Definition 5.1
-- statement:
--   Players form a finite set; each has actions $\{0,1\}$; $G_{ij}=A^{ij}$ is the $2\times2$ payoff matrix of player $i$ in its sub-game with $j\ne i$. Against mixed strategies $\sigma$, player $i$ playing $a$ gets $u_i(a,\sigma)=\sum_{j\ne i}\sum_b A^{ij}_{ab}\sigma_j(b)$. A profile is an **$\varepsilon$-WSNE** if every $\sigma_i$ is a distribution on $\{0,1\}$ and every action played with positive probability is an $\varepsilon$-best response (compared with pure deviations, equivalently mixed ones).
--
--   **Restricted** (Definition 5.1): for all $i$ and $j\neq i$, $A^{ij}\in\{0,1,2\}^{2\times2}$ is diagonal or anti-diagonal; the graph with an edge $j\to i$ when $A^{ij}\ne0$ has a bipartite underlying undirected graph; every player has at most two in-neighbours and at most two out-neighbours.
-- source:
--   Batziou, Fearnley, Ghosh and Savani, The Complexity of Sparse Win-Lose Bimatrix Games, arXiv:2602.18380v2, Definition 5.1, pp. 10–11 (PDF 12–13)

import Mathlib

set_option autoImplicit false

namespace SparseWinLose

open scoped BigOperators

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Utility in a two-action polymatrix game** (arXiv:2602.18380v2, Definition 5.1, p. 10
(PDF 12)): player `i` playing action `a` against the mixed strategies `σ` of the others receives
`∑_{j ≠ i} ∑_b A^{ij}_{a b} σ_j(b)`, where `G i j = A^{ij}` is the `2 × 2` matrix of the sub-game of
`i` with `j` (`G i j a b` is `i`'s payoff when `i` plays `a` and `j` plays `b`).

**Formalization Note** Players form a finite type `ι`; actions are `Fin 2 = {0, 1}`; the entry
`G i i` is ignored (the paper defines `A^{ij}` only for `j ≠ i`). The paper's utility of a pure
profile is the special case of point-mass `σ`. -/
def polyUtil (G : ι → ι → Fin 2 → Fin 2 → ℝ) (σ : ι → Fin 2 → ℝ) (i : ι) (a : Fin 2) : ℝ :=
  ∑ j, if j = i then 0 else ∑ b, G i j a b * σ j b

/-- **ε-well-supported Nash equilibrium of a two-action polymatrix game** (the notion of the
ε-RePolymatrix problem, arXiv:2602.18380v2, Definition 5.1, p. 11 (PDF 13): "to find an ε-WSNE of
a polymatrix game"): every player's mixed strategy `σ i` is a distribution on `{0, 1}`, and every
action played with positive probability is an ε-best response to the others' mixed strategies.

**Formalization Note** The paper defines ε-WSNE only for bimatrix games (§3, p. 4 (PDF 6)); this is
its polymatrix analogue, as used in Appendix A and Lemma 4. Deviations are compared with pure
actions `a′`; by linearity this is the same as comparing with every mixed deviation. -/
def IsPolyWSNE (ε : ℝ) (G : ι → ι → Fin 2 → Fin 2 → ℝ) (σ : ι → Fin 2 → ℝ) : Prop :=
  (∀ i, σ i ∈ stdSimplex ℝ (Fin 2)) ∧
    ∀ i a, 0 < σ i a → ∀ a', polyUtil G σ i a' ≤ polyUtil G σ i a + ε

/-- **The restricted polymatrix games of ε-RePolymatrix** (arXiv:2602.18380v2, Definition 5.1,
pp. 10–11 (PDF 12–13)). Every player has the two actions `{0, 1}` and, for all `i` and `j ≠ i`:
* all payoffs are from `{0, 1, 2}`: `A^{ij} ∈ {0,1,2}^{2×2}`;
* `A^{ij}` is diagonal (`A^{ij}_{01} = A^{ij}_{10} = 0`) or anti-diagonal
  (`A^{ij}_{00} = A^{ij}_{11} = 0`);
* the game is bipartite: with an edge `j → i` whenever `A^{ij} ≠ 0`, the underlying undirected graph
  is bipartite (a two-colouring `side` separates the ends of every edge);
* in-degree at most two: at most two players `j ≠ i` have `A^{ij} ≠ 0`;
* out-degree at most two: at most two players `j ≠ i` have `A^{ji} ≠ 0`.

**Formalization Note** "There exist at most two players k and k′ such that A^{ij} = 0 for all
j ∉ {k, k′}" is written as a cardinality bound on `{j ≠ i : A^{ij} ≠ 0}`. Decidability of the
filters is classical. -/
def IsRestricted (G : ι → ι → Fin 2 → Fin 2 → ℝ) : Prop :=
  (∀ i j, j ≠ i → ∀ a b, G i j a b = 0 ∨ G i j a b = 1 ∨ G i j a b = 2) ∧
    (∀ i j, j ≠ i → (G i j 0 1 = 0 ∧ G i j 1 0 = 0) ∨ (G i j 0 0 = 0 ∧ G i j 1 1 = 0)) ∧
    (∃ side : ι → Bool, ∀ i j, j ≠ i → G i j ≠ 0 → side i ≠ side j) ∧
    (open Classical in ∀ i, (Finset.univ.filter (fun j => j ≠ i ∧ G i j ≠ 0)).card ≤ 2) ∧
    (open Classical in ∀ i, (Finset.univ.filter (fun j => j ≠ i ∧ G j i ≠ 0)).card ≤ 2)

end SparseWinLose


