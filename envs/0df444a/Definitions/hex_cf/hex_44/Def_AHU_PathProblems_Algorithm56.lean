-- Prove2me | Definitions.hex_cf.hex_44.Def_AHU_PathProblems_Algorithm56
-- name    : AHU_PathProblems_Algorithm56
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T12:53:37.774627+00:00
-- url     : https://prove2.me/theorems/cf44bddd-99be-5d11-ad23-cc38ccec0bc4
-- title:
--   Algorithm 5.6 (Dijkstra's algorithm) as a relational execution with its step count, and shortest-path costs
-- statement:
--   Input: a directed graph $G=(V,E)$, a source $v_0$ and labels $l$ in $[0,+\infty]$. Labels are nonnegative reals on edges, $l(v_i,v_j)=+\infty$ for a non-edge with $v_i\ne v_j$, and $l(v,v)=0$.
--
--   The algorithm (Fig. 5.24):
--   1. $S\leftarrow\{v_0\}$;
--   2. $D[v_0]\leftarrow0$;
--   3. for $v\in V-\{v_0\}$ do $D[v]\leftarrow l(v_0,v)$;
--   4. while $S\ne V$:
--   5. choose any $w\in V-S$ with $D[w]$ minimal;
--   6. add $w$ to $S$;
--   7. for each $v\in V-S$:
--   8. $D[v]\leftarrow\min(D[v],D[w]+l(w,v))$.
--
--   **Cost model.** One step per elementary statement and per vertex scanned:
--   * lines 1–3 cost $2+(\|V\|-1)$;
--   * in each iteration, line 5 costs $|V-S|$, line 6 costs $1$ and lines 7–8 cost $|V-S|$ (after line 6).
--
--   The **length** of a path is the sum of the labels of its edges. `IsShortestPathCost E l v₀ v d` says one of two things:
--   * some path of $E$ from $v_0$ to $v$ has length $d$, and every such path has length $\ge d$ (so $d$ is the minimum, and it is attained); or
--   * there is no path and $d=+\infty$.
-- source:
--   Aho, Hopcroft & Ullman, The Design and Analysis of Computer Algorithms (1974), §5.10, Fig. 5.24, p. 208 (Algorithm 5.6) and proof of Theorem 5.8

import Mathlib
import Definitions.hex_0c.hex_4c.Def_AHU_PathProblems_DiPath

namespace AHU.PathProblems

open scoped ENNReal

/-!
# Algorithm 5.6 (Dijkstra's algorithm), with its cost model, and shortest-path costs

AHU 1974, §5.10, Fig. 5.24, p. 208 (PDF 217). Input: a directed graph `G = (V, E)`, a source
`v₀ ∈ V` and a function `l` from edges to nonnegative reals, with `l(v_i, v_j) = +∞` if
`(v_i, v_j)` is not an edge, `v_i ≠ v_j`, and `l(v, v) = 0`. Values are in `ℝ≥0∞`
(nonnegative reals and `+∞`), where `MIN` is `min`.

```
begin
1.   S ← {v₀};
2.   D[v₀] ← 0;
3.   for each v in V − {v₀} do D[v] ← l(v₀, v);
4.   while S ≠ V do
     begin
5.     choose a vertex w in V − S such that D[w] is a minimum;
6.     add w to S;
7.     for each v in V − S do
8.       D[v] ← MIN(D[v], D[w] + l(w, v))
     end
end
```

Line 5 chooses *any* minimizing vertex (ties arbitrary), so an execution is a relation.

**Cost model** (proof of Theorem 5.8, p. 208): one step per elementary statement and per vertex
scanned: lines 1, 2 cost 1 each, line 3 costs `‖V‖ − 1`; in an iteration of the `while` loop,
line 5 scans `V − S` (`|V − S|` steps), line 6 costs 1 and lines 7–8 cost one step per vertex of
`V − S` (after line 6).
-/

/-- The state `(S, D)` of Algorithm 5.6. -/
structure DState (V : Type*) where
  /-- The set `S` of vertices whose shortest distance is known. -/
  S : Finset V
  /-- The array `D`. -/
  D : V → ℝ≥0∞

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The state after lines 1–3. -/
def dInit (l : V → V → ℝ≥0∞) (v₀ : V) : DState V where
  S := {v₀}
  D := fun v => if v = v₀ then 0 else l v₀ v

/-- The cost of lines 1–3: `1 + 1 + (‖V‖ − 1)`. -/
def dInitCost (V : Type*) [Fintype V] : ℕ := 1 + 1 + (Fintype.card V - 1)

/-- One iteration of lines 5–8 with its cost: `w ∈ V − S` minimizes `D` over `V − S`. -/
inductive DStep (l : V → V → ℝ≥0∞) : DState V → ℕ → DState V → Prop
  | mk {s : DState V} {w : V} :
      w ∉ s.S → (∀ u, u ∉ s.S → s.D w ≤ s.D u) →
      DStep l s ((Finset.univ \ s.S).card + 1 + (Finset.univ \ insert w s.S).card)
        { S := insert w s.S
          D := fun v => if v ∈ insert w s.S then s.D v else min (s.D v) (s.D w + l w v) }

/-- The `while` loop of lines 4–8, run to termination (`S = V`) at total cost `t`. -/
inductive DLoop (l : V → V → ℝ≥0∞) : DState V → ℕ → DState V → Prop
  | done {s : DState V} : s.S = Finset.univ → DLoop l s 0 s
  | step {s s' s'' : DState V} {t t' : ℕ} :
      s.S ≠ Finset.univ → DStep l s t s' → DLoop l s' t' s'' → DLoop l s (t + t') s''

/-- The sum of the labels of the edges of the path `v, u₁, …, u_k`. -/
def pathLength (l : V → V → ℝ≥0∞) : V → List V → ℝ≥0∞
  | _, [] => 0
  | v, u :: rest => l v u + pathLength l u rest

/-- `d` is the minimum, over all paths `P` of `E` from `v₀` to `v`, of the sum of the labels of
the edges of `P` (attained by some path); `d = +∞` when there is no path. -/
def IsShortestPathCost (E : V → V → Prop) (l : V → V → ℝ≥0∞) (v₀ v : V) (d : ℝ≥0∞) : Prop :=
  (∃ p, IsPathFrom E v₀ v p ∧ pathLength l v₀ p = d ∧
      ∀ q, IsPathFrom E v₀ v q → d ≤ pathLength l v₀ q) ∨
    ((∀ q, ¬ IsPathFrom E v₀ v q) ∧ d = ⊤)

/-- Non-vacuity: on one vertex the loop does not run. -/
example : DLoop (V := Fin 1) (fun _ _ => 0) (dInit (fun _ _ => 0) 0) 0
    (dInit (fun _ _ => 0) 0) :=
  DLoop.done (by decide)

end AHU.PathProblems


