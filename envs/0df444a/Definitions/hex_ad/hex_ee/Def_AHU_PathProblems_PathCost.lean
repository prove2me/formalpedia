-- Prove2me | Definitions.hex_ad.hex_ee.Def_AHU_PathProblems_PathCost
-- name    : AHU_PathProblems_PathCost
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T12:53:33.411377+00:00
-- url     : https://prove2.me/theorems/adeec869-80ca-5773-8b80-1ac8835a7019
-- title:
--   Labels of paths, the costs $c(v,w)$ and the matrix $A_G$
-- statement:
--   Let $V=\{v_1,\dots,v_n\}$ (encoded as `Fin n`). Let $E$ be the edge relation and $l:V\times V\to S$ a labeling into a closed semiring.
--
--   * The **label of a path** $v,u_1,\dots,u_k$ is $l(v,u_1)\cdot l(u_1,u_2)\cdots l(u_{k-1},u_k)$, the labels taken in order. The path of zero length has label $1$.
--   * The **cost** $c(v,w)$ is the countable sum, over all paths of $E$ from $v$ to $w$, of their labels. The sum over the empty set of paths is $0$.
--   * $A_G$ is the $n\times n$ matrix whose $ij$th entry is $l(v_i,v_j)$.
-- source:
--   Aho, Hopcroft & Ullman, The Design and Analysis of Computer Algorithms (1974), §5.6, p. 197 (label of a path, c(v, w)) and §5.9, p. 202 (A_G)

import Mathlib
import Definitions.hex_7a.hex_bd.Def_AHU_PathProblems_ClosedSemiring
import Definitions.hex_0c.hex_4c.Def_AHU_PathProblems_DiPath

namespace AHU.PathProblems

/-!
# Labels of paths, the costs `c(v, w)` and the matrix `A_G` (AHU 1974, pp. 197, 202)

Let `G = (V, E)` be a directed graph with `V = {v₁, …, v_n}` (encoded as `Fin n`, `v_i ↦ i − 1`)
and `l : V × V → S` a labeling into a closed semiring, with `l(v_i, v_j) = 0` if `(v_i, v_j) ∉ E`
(Algorithm 5.5, p. 198).

* The label of a path is the product of the labels of its edges, taken in order; the path of
  zero length has label `1` (p. 197).
* `c(v, w)` is the sum of the labels of all paths from `v` to `w` (possibly infinitely many,
  countably many since `V` is finite); the sum over an empty set of paths is `0` (p. 197).
* `A_G` is the `n × n` matrix whose `ij`th entry is `l(v_i, v_j)` (p. 202).
-/

universe u

/-- The label of the path `v, u₁, …, u_k`: `l(v, u₁) · l(u₁, u₂) ⋯ l(u_{k−1}, u_k)`, and `1` for
the path of zero length (p. 197). -/
def pathLabel {S : Type u} [Semiring S] {V : Type*} (l : V → V → S) : V → List V → S
  | _, [] => 1
  | v, u :: rest => l v u * pathLabel l u rest

/-- The cost `c(v, w)`: the countable sum, over all paths `p` of `E` from `v` to `w`, of the label
of `p` (p. 197). -/
def pathCost {S : Type u} [Semiring S] [CountableSum S] {n : ℕ} (E : Fin n → Fin n → Prop)
    (l : Fin n → Fin n → S) (v w : Fin n) : S :=
  csum (fun p : DiPath E v w => pathLabel l v p.1)

/-- The matrix `A_G` whose `ij`th entry is `l(v_i, v_j)` (p. 202). -/
def labelMatrix {S : Type u} {n : ℕ} (l : Fin n → Fin n → S) : Matrix (Fin n) (Fin n) S :=
  Matrix.of l

end AHU.PathProblems


