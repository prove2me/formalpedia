-- Prove2me | Definitions.hex_34.hex_20.Def_AHU_PathProblems_Algorithm51
-- name    : AHU_PathProblems_Algorithm51
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T12:51:46.894663+00:00
-- url     : https://prove2.me/theorems/3420ae3a-50cf-5227-b0b4-75b60603546c
-- title:
--   Algorithm 5.1 (Kruskal's algorithm) as a relational execution, with the cost model of the proof of Theorem 5.1
-- statement:
--   Algorithm 5.1 (Fig. 5.2) keeps a set $T$ of tree edges, a collection $VS$ of disjoint vertex sets and a priority queue $Q$ of edges.
--   * Lines 1–4: $T\leftarrow\emptyset$; $Q\leftarrow$ all edges of $E$; $VS\leftarrow$ the singletons $\{v\}$.
--   * While $\|VS\|>1$:
--     * (lines 6–7) remove from $Q$ an edge $(v,w)$ of lowest cost; any lowest-cost edge may be chosen;
--     * (line 8) if $v$ and $w$ are in different sets $W_1,W_2$ of $VS$, then (line 9) replace $W_1,W_2$ by $W_1\cup W_2$ and (line 10) add $(v,w)$ to $T$.
--
--   $VS$ is stored as a name array: $x$ and $y$ are in the same set iff they have the same name. A run of the loop from a state until $\|VS\|\le1$ records the number $d$ of iterations (edges examined) and the time spent. If $Q$ runs empty while $\|VS\|>1$, line 6 cannot be executed and there is no run.
--
--   **Cost model.** This is the implementation the proof of Theorem 5.1 assumes:
--   * $Q$ is a heap (§3.4). Building it costs $\|E\|$. Deleting the minimum of a heap of $m$ edges costs $\lfloor\log_2m\rfloor+1$.
--   * Line 8 costs $1$.
--   * Line 9 relabels the smaller of $W_1,W_2$ (ties either way) with the name of the larger, at cost $|\text{smaller}|$.
--   * Line 10 costs $1$.
--   * Lines 1 and 2 cost $1$ each, line 4 costs $\|V\|$, so lines 1–4 cost $2+\|E\|+\|V\|$.
-- source:
--   Aho, Hopcroft & Ullman, The Design and Analysis of Computer Algorithms (1974), §5.1, Fig. 5.2, p. 173 and proof of Theorem 5.1, p. 176

import Mathlib

namespace AHU.PathProblems

/-!
# Algorithm 5.1 (Kruskal's algorithm), with its cost model

AHU 1974, §5.1, Fig. 5.2, p. 173 (PDF 182), and the proof of Theorem 5.1, p. 176 (PDF 185).

```
begin
1.   T ← ∅;
2.   VS ← ∅;
3.   construct a priority queue Q containing all edges in E;
4.   for each vertex v ∈ V do add {v} to VS;
5.   while ‖VS‖ > 1 do
     begin
6.     choose (v, w), an edge in Q of lowest cost;
7.     delete (v, w) from Q;
8.     if v and w are in different sets W₁ and W₂ in VS then
       begin
9.       replace W₁ and W₂ in VS by W₁ ∪ W₂;
10.      add (v, w) to T
       end
     end
end
```

The state holds `T`, `Q` and the collection `VS` of disjoint vertex sets, the latter as a name
array (`name x = name y` iff `x` and `y` are in the same set of `VS`; initially `name = id`, the
singletons of line 4). Line 6 chooses *any* edge of lowest cost (ties are broken arbitrarily), so
an execution is a relation.

**Cost model** (the implementation of the proof of Theorem 5.1, p. 176):
* `Q` is a heap (§3.4): line 3 builds it in `‖E‖` steps, and lines 6–7 delete the minimum of a
  heap of `m` elements in `⌊log₂ m⌋ + 1` steps.
* `VS` is a name array with sizes; line 8 compares two names (1 step); line 9 relabels the
  smaller of `W₁`, `W₂` (ties arbitrary) to the name of the larger, `|smaller|` steps; line 10 is
  1 step; lines 1, 2 are 1 step each and line 4 is `‖V‖` steps.

`KLoop c s d t s'` executes the `while` loop of lines 5–10 from `s` until `‖VS‖ ≤ 1`, with `d`
iterations at total cost `t`, ending in `s'`. If `Q` runs empty while `‖VS‖ > 1` (a disconnected
graph), line 6 cannot be executed and there is no such run.
-/

/-- The state `(T, VS, Q)` of Algorithm 5.1; `VS` is the partition of `V` by `name`. -/
structure KState (V : Type*) where
  /-- The edges of the tree built so far. -/
  T : Finset (Sym2 V)
  /-- `VS`: `x` and `y` are in the same set iff `name x = name y`. -/
  name : V → V
  /-- The priority queue `Q`, as the set of edges it contains. -/
  Q : Finset (Sym2 V)

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- `‖VS‖`, the number of sets in `VS`. -/
def KState.numSets (s : KState V) : ℕ := (Finset.univ.image s.name).card

/-- The set of `VS` containing `u`. -/
def KState.setOf (s : KState V) (u : V) : Finset V :=
  Finset.univ.filter (fun x => s.name x = s.name u)

/-- The state after lines 1–4: `T = ∅`, `VS` the singletons, `Q` all edges of `G`. -/
def kInit (G : SimpleGraph V) [DecidableRel G.Adj] : KState V where
  T := ∅
  name := id
  Q := G.edgeFinset

/-- The cost of lines 1–4: `1 + 1 + ‖E‖ + ‖V‖`. -/
def kInitCost (G : SimpleGraph V) [DecidableRel G.Adj] : ℕ :=
  1 + 1 + G.edgeFinset.card + Fintype.card V

/-- One iteration of lines 6–10, with its cost: an edge `s(v, w)` of lowest cost is removed from
`Q` (cost `⌊log₂ ‖Q‖⌋ + 1`); line 8 costs 1; if `v` and `w` lie in different sets, the smaller
set (`small` is `v` or `w`, ties either way) is relabelled to the name of the other (cost
`|smaller|`, line 9) and `s(v, w)` is added to `T` (cost 1, line 10). -/
inductive KStep (c : Sym2 V → ℝ) : KState V → ℕ → KState V → Prop
  /-- `v` and `w` are in the same set: the edge is discarded. -/
  | reject {s : KState V} {v w : V} :
      s(v, w) ∈ s.Q → (∀ e ∈ s.Q, c s(v, w) ≤ c e) → s.name v = s.name w →
      KStep c s (Nat.log 2 s.Q.card + 1 + 1) { s with Q := s.Q.erase s(v, w) }
  /-- `v` and `w` are in different sets `W₁`, `W₂`: merge them and add the edge to `T`. -/
  | merge {s : KState V} {v w small large : V} :
      s(v, w) ∈ s.Q → (∀ e ∈ s.Q, c s(v, w) ≤ c e) → s.name v ≠ s.name w →
      ((small = v ∧ large = w) ∨ (small = w ∧ large = v)) →
      (s.setOf small).card ≤ (s.setOf large).card →
      KStep c s (Nat.log 2 s.Q.card + 1 + 1 + (s.setOf small).card + 1)
        { T := insert s(v, w) s.T
          name := fun x => if s.name x = s.name small then s.name large else s.name x
          Q := s.Q.erase s(v, w) }

/-- The `while` loop of lines 5–10: `KLoop c s d t s'` runs it from `s` to termination
(`‖VS‖ ≤ 1`) in `d` iterations at total cost `t`, ending in `s'`. -/
inductive KLoop (c : Sym2 V → ℝ) : KState V → ℕ → ℕ → KState V → Prop
  | done {s : KState V} : s.numSets ≤ 1 → KLoop c s 0 0 s
  | step {s s' s'' : KState V} {d t t' : ℕ} :
      1 < s.numSets → KStep c s t s' → KLoop c s' d t' s'' → KLoop c s (d + 1) (t + t') s''

/-- Non-vacuity: on one vertex the loop does not run. -/
example : KLoop (V := Fin 1) (fun _ => 0) (kInit ⊥) 0 0 (kInit ⊥) :=
  KLoop.done (by decide)

end AHU.PathProblems


