-- Prove2me | Definitions.hex_95.hex_e3.Def_AHU_UnionFind_Algorithm43
-- name    : AHU_UnionFind_Algorithm43
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T12:53:24.749481+00:00
-- url     : https://prove2.me/theorems/95e36b60-e333-58fd-8bb1-9d2c545e86b7
-- title:
--   Algorithm 4.3 (union by size with path compression) as a relational execution with its cost model
-- statement:
--   Instructions on $n$ elements: $\mathrm{UNION}(i,j,k)$ and $\mathrm{FIND}(i)$ with $i,j,k\in\{1,\dots,n\}$. The state consists of the arrays FATHER, COUNT, NAME of Algorithm 4.3; initially every vertex $v_i$ is a one-vertex tree with COUNT $=1$ and NAME $=i$.
--
--   * $\mathrm{FIND}(i)$ (Fig. 4.18): let $i=v_0,v_1,\dots,r$ be the path from $v_i$ to the root $r$ of its tree; every vertex of the path other than $r$ becomes a son of $r$ (path compression). **Cost:** the number of vertices on the path, both ends included.
--   * $\mathrm{UNION}(i,j,k)$ (Fig. 4.19): the sets named $i$ and $j$ must be two current sets (with distinct roots $r_i$, $r_j$, NAME$[r_i]=i$, NAME$[r_j]=j$) and $k$ must not be the name of a third set. The root with the smaller COUNT becomes a son of the other ("SMALL" under "LARGE"); at equal counts the $m$-th UNION of the run uses a tie bit $\mathrm{tie}(m)$ (true: $r_i$ is SMALL, as in the printed code). Then COUNT[LARGE] $\leftarrow$ COUNT[LARGE] + COUNT[SMALL] and NAME[LARGE] $\leftarrow k$. **Cost:** 1.
--
--   $\mathrm{Run}(\mathrm{tie},0,\mathrm{init}_n,\sigma,\mathrm{cost},s)$ says that Algorithm 4.3, breaking ties by tie, executes $\sigma$ from the initial state with total cost cost, ending in state $s$. The variant without path compression (FIND leaves the forest unchanged; the setting of Lemma 4.1) is $\mathrm{RunWith}(\mathrm{false},\dots)$. countUnions and countFinds count the instructions of each kind.
--
--   **Formalization Note** Elements, vertices and set names are `Fin n`. The ROOT array is not stored: the root of the set named $i$ is the root $r$ with NAME$[r]=i$, unique because no two sets share a name; this is what ROOT$[i]$ points to. A run exists exactly when the sequence satisfies the book's standing assumptions (p. 124), so statements quantifying over runs range over the book's sequences. The responses printed by FIND are not recorded; only the forest and the cost are.
-- source:
--   Aho, Hopcroft & Ullman, The Design and Analysis of Computer Algorithms (1974), Algorithm 4.3, pp. 131–133 (with §4.6, p. 124, and the cost model, p. 133)

import Mathlib
import Definitions.hex_93.hex_e7.Def_AHU_UnionFind_Forest

namespace AHU.UnionFind

/-!
# Algorithm 4.3 (fast disjoint-set union), with its cost model

Aho, Hopcroft & Ullman (1974), §4.6 p. 124 (PDF 133) and §4.7, pp. 131–133 (PDF 140–142).

* Elements and set names are `1, …, n`, encoded as `Fin n` (`i ↦ i − 1`); vertex `v_i` of the
  forest represents element `i`, so `ELEMENT[i] = v_i` is the identity and vertices are `Fin n`.
* Initially element `i` is by itself in a set named `i`: `FATHER[v_i] = 0`, `COUNT[v_i] = 1`,
  `NAME[v_i] = i`.
* `UNION(i, j, k)` (p. 124): the two disjoint sets named `i` and `j` are replaced by their union,
  named `k`; no two sets are ever given the same name. The root of the set named `i` is the
  (unique) root `r` with `NAME[r] = i` — this is `ROOT[i]` of Fig. 4.19. The root of the tree with
  fewer vertices (`COUNT`) becomes a son of the other root; ties are broken arbitrarily
  (Lemma 4.1, p. 130): at a tie the `m`-th UNION of the run uses `tie m` (`true`: the root of set
  `i` becomes the son, as in the printed `wlg` of Fig. 4.19). Cost: 1 time unit (p. 133).
* `FIND(i)` (Fig. 4.18): follow the path `i = v_0, v_1, …, r` to the root, print `NAME[r]`, and
  make every vertex of the path except `r` a son of `r` (path compression). Cost: the number of
  vertices on the path, both ends included (p. 133).

`RunWith pc tie m s σ cost s'` executes the instruction list `σ` from state `s`, where `m` is the
number of UNIONs executed before (it indexes `tie`); `pc = true` is Algorithm 4.3, `pc = false`
the same algorithm without path compression (the setting of Lemma 4.1, p. 130). A run exists
exactly when every UNION names two distinct current sets and a name not used by a third set.
-/

/-- An instruction on elements and set names `Fin n`. -/
inductive Instr (n : ℕ) where
  /-- `UNION(i, j, k)`: merge the sets named `i` and `j`, call the union `k`. -/
  | union (i j k : Fin n)
  /-- `FIND(i)`: the name of the set containing element `i`. -/
  | find (i : Fin n)
  deriving DecidableEq

/-- Whether an instruction is a `UNION`. -/
def Instr.isUnion {n : ℕ} : Instr n → Bool
  | .union _ _ _ => true
  | .find _ => false

/-- The arrays `FATHER` (`none` = 0, a root), `COUNT` and `NAME` of Algorithm 4.3 (p. 132). -/
structure State (n : ℕ) where
  father : Fin n → Option (Fin n)
  count : Fin n → ℕ
  name : Fin n → Fin n

/-- Initialization (p. 132): every vertex is a one-vertex tree, `COUNT = 1`, `NAME[v_i] = i`. -/
def init (n : ℕ) : State n where
  father := fun _ => none
  count := fun _ => 1
  name := id

/-- `r` is the root of the tree of the set named `k`. -/
def State.IsSetRoot {n : ℕ} (s : State n) (k r : Fin n) : Prop :=
  s.father r = none ∧ s.name r = k

/-- `IsRootPath f v l`: `l = [v, v₁, …, r]` is the path from `v` to the root `r` of its tree. -/
inductive IsRootPath {n : ℕ} (f : Fin n → Option (Fin n)) : Fin n → List (Fin n) → Prop
  | root {v : Fin n} : f v = none → IsRootPath f v [v]
  | step {v w : Fin n} {l : List (Fin n)} : f v = some w → IsRootPath f w l → IsRootPath f v (v :: l)

/-- Path compression (Fig. 4.18): every vertex `w ≠ r` on the path `l` gets `FATHER[w] ← r`. -/
def State.compress {n : ℕ} (s : State n) (l : List (Fin n)) (r : Fin n) : State n :=
  { s with father := fun w => if w ∈ l ∧ w ≠ r then some r else s.father w }

/-- The body of Fig. 4.19 with `SMALL = small`, `LARGE = large`:
`FATHER[SMALL] ← LARGE; COUNT[LARGE] ← COUNT[LARGE] + COUNT[SMALL]; NAME[LARGE] ← k`. -/
def State.link {n : ℕ} (s : State n) (small large k : Fin n) : State n where
  father := Function.update s.father small (some large)
  count := Function.update s.count large (s.count large + s.count small)
  name := Function.update s.name large k

/-- `(SMALL, LARGE)` for the roots `ri` (set `i`) and `rj` (set `j`): the root with the smaller
`COUNT` is `SMALL`; at a tie the bit `b` decides (`true`: `SMALL = ri`). -/
def State.smallLarge {n : ℕ} (s : State n) (ri rj : Fin n) (b : Bool) : Fin n × Fin n :=
  if s.count ri < s.count rj then (ri, rj)
  else if s.count rj < s.count ri then (rj, ri)
  else if b then (ri, rj) else (rj, ri)

/-- One instruction: `Step pc tie m s ins cost m' s'` (`m` = UNIONs executed so far). -/
inductive Step {n : ℕ} (pc : Bool) (tie : ℕ → Bool) :
    ℕ → State n → Instr n → ℕ → ℕ → State n → Prop
  /-- `FIND(i)`: cost = number of vertices on the path from `i` to its root `r`. -/
  | find {m : ℕ} {s : State n} {i r : Fin n} {l : List (Fin n)} :
      IsRootPath s.father i l → l.getLast? = some r →
      Step pc tie m s (.find i) l.length m (if pc then s.compress l r else s)
  /-- `UNION(i, j, k)`: cost 1. -/
  | union {m : ℕ} {s : State n} {i j k ri rj : Fin n} :
      s.IsSetRoot i ri → s.IsSetRoot j rj → ri ≠ rj →
      (∀ r : Fin n, s.IsSetRoot k r → r = ri ∨ r = rj) →
      Step pc tie m s (.union i j k) 1 (m + 1)
        (s.link (s.smallLarge ri rj (tie m)).1 (s.smallLarge ri rj (tie m)).2 k)

/-- Execution of an instruction list, accumulating the cost. -/
inductive RunWith {n : ℕ} (pc : Bool) (tie : ℕ → Bool) :
    ℕ → State n → List (Instr n) → ℕ → State n → Prop
  | nil (m : ℕ) (s : State n) : RunWith pc tie m s [] 0 s
  | cons {m m' : ℕ} {s s' s'' : State n} {ins : Instr n} {rest : List (Instr n)} {c c' : ℕ} :
      Step pc tie m s ins c m' s' → RunWith pc tie m' s' rest c' s'' →
      RunWith pc tie m s (ins :: rest) (c + c') s''

/-- Algorithm 4.3: union by size with path compression. `Run tie 0 (init n) σ cost s` says that
Algorithm 4.3, breaking the `m`-th UNION's tie by `tie m`, executes `σ` from the initial state at
total cost `cost`, ending in state `s`. -/
abbrev Run {n : ℕ} (tie : ℕ → Bool) : ℕ → State n → List (Instr n) → ℕ → State n → Prop :=
  RunWith true tie

/-- Number of `UNION` instructions in `σ`. -/
def countUnions {n : ℕ} (σ : List (Instr n)) : ℕ := (σ.filter Instr.isUnion).length

/-- Number of `FIND` instructions in `σ`. -/
def countFinds {n : ℕ} (σ : List (Instr n)) : ℕ := (σ.filter (fun x => !x.isUnion)).length

example : Run (n := 2) (fun _ => true) 0 (init 2) [] 0 (init 2) := RunWith.nil 0 _

/-- Non-vacuity check: `UNION(1, 2, 2)` then `FIND(1)` on two elements runs at cost `1 + 2`. -/
example : ∃ s, Run (n := 2) (fun _ => true) 0 (init 2) [.union 0 1 1, .find 0] 3 s := by
  refine ⟨_, RunWith.cons (c := 1) (c' := 2)
    (Step.union (ri := 0) (rj := 1) ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ (by decide) ?_)
    (RunWith.cons (c' := 0) (Step.find (l := [0, 1]) (r := 1) ?_ rfl) (RunWith.nil _ _))⟩
  · intro r hr
    fin_cases r <;> simp_all [State.IsSetRoot, init]
  · refine IsRootPath.step (w := 1) ?_ (IsRootPath.root ?_) <;>
      simp [State.link, State.smallLarge, init, Function.update]

end AHU.UnionFind


