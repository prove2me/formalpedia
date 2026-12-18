-- Prove2me | Definitions.hex_d3.hex_9a.Def_P06_ClauseTreeSelector
-- name    : P06_ClauseTreeSelector
-- status  : Definition
-- author  : @hao jia
-- created : 2026-12-18T07:16:52.309068+00:00
-- url     : https://prove2.me/theorems/d39a9362-5f28-55b9-ac25-6898e7723b98
-- title:
--   Fixed-order clause-forest selector, four-state tables and charged reconstruction
-- statement:
--   A topological forest on n vertices stores signed reference heads, a functional parent map and duplicate-free child lists, with children preceding parents. A separate permutation fixes the clause order. For query v the incident edges point away from v; active child coordinates flip other reference heads. The selector is the truth indicator that v is first uncovered, and the subset sum over GF(2) gives its squarefree coefficients. The executable model uses four states per vertex, optional natural-number scores, vector-backed tables and predecessor reconstruction. The Meter definitions specify the counted operations.
-- source:
--   P06 fixed-order clause-tree selector subproblem: coefficient parity, dynamic programming and witness reconstruction on topological forests.

import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Data.ZMod.Basic

namespace P06ClauseTreeDP

abbrev F2 := ZMod 2

/-- Membership of the vertex and existence of a pin in the open component. -/
abbrev State := Bool × Bool

/-- `none` is infeasibility; `some d` is a feasible score of `d` retained edges. -/
abbrev Score := Option ℕ

def maxScore : Score → Score → Score
  | none, b => b
  | some a, none => some a
  | some a, some b => some (max a b)

/-- The kept-edge alternative: opposite membership bits and merged pin flags. -/
def keepState (p c : State) : Option State :=
  if p.1 != c.1 then some (p.1, p.2 || c.2) else none

/--
The deleted-edge alternative. `headIsParent` fixes the parent bit to zero;
otherwise the child bit is zero.  Deletion pins the head, and the child's
component is closed immediately, so it must then contain a pin.
-/
def deleteState (headIsParent : Bool) (p c : State) : Option State := Id.run do
  let headBit := if headIsParent then p.1 else c.1
  if headBit then return none
  let childPinnedAfterDelete := c.2 || (!headIsParent)
  if !childPinnedAfterDelete then return none
  let parentPinnedAfterDelete := p.2 || headIsParent
  return some (p.1, parentPinnedAfterDelete)
def edgeApply (headIsParent keep : Bool) (parent child : State) : Option State :=
  if keep then keepState parent child else deleteState headIsParent parent child

def edgeBonus (keep : Bool) : ℕ := if keep then 1 else 0


/-- The four keys, used to enumerate every parent/child state pair. -/
def states : List State :=
  [ (false, false), (false, true), (true, false), (true, true) ]

def scoreMaxList : List Score → Score
  | [] => none
  | x :: xs => maxScore x (scoreMaxList xs)
/-- Feasible local outcomes for one parent/child state pair. -/
def edgeOutcomes (headIsParent : Bool) (p c : State)
    (parentScore childScore : Score) : List (State × ℕ) :=
  match parentScore, childScore with
  | some a, some b =>
      (match keepState p c with
        | none => []
        | some s => [(s, a + b + 1)]) ++
      (match deleteState headIsParent p c with
        | none => []
        | some s => [(s, a + b)])
  | _, _ => []
/-- The four-state transition recurrence for one child edge. -/
def mergeEntry (headIsParent : Bool) (parent child : State → Score)
    (target : State) : Score :=
  scoreMaxList <| (states.flatMap fun p =>
    states.flatMap fun c =>
      (edgeOutcomes headIsParent p c (parent p) (child c)).filterMap
        (fun out => if out.1 = target then some (some out.2) else none))
def mergeTable (headIsParent : Bool) (parent child : State → Score) :
    State → Score :=
  mergeEntry headIsParent parent child

/-- Intrinsic pin initialization: a pinned vertex starts with a pinned open component. -/
def initializeRoot (pin : Option Bool) : State → Score
  | (bit, hasPin) =>
      match pin with
      | none => if hasPin then none else some 0
      | some required =>
          if bit = required && hasPin then some 0 else none
/-- A finite rooted forest represented by topologically ordered vertex indices.
Every child's index is strictly smaller than its parent's, and the functional
parent map guarantees that each non-root vertex has a unique parent. -/
structure TopologicalForest (n : ℕ) where
  pin : Fin n → Option Bool
  parent : Fin n → Option (Bool × Fin n)
  children : Fin n → List (Bool × Fin n)
  child_parent : ∀ (v : Fin n) (head : Bool) (child : Fin n),
    (head, child) ∈ children v ↔ parent child = some (head, v)
  children_nodup : ∀ v, (children v).Nodup
  child_before_parent : ∀ (v : Fin n) (head : Bool) (child : Fin n),
    (head, child) ∈ children v → child.val < v.val

/-- A coefficient support is represented by an explicit finite set of subsets. -/
abbrev Support (n : ℕ) := Finset (Finset (Fin n))

noncomputable def selectorDegree {n : ℕ} (s : Support n) : Option ℕ := by
  classical
  exact if h : s.Nonempty then some (s.sup fun t => t.card) else none

/-- An ordinary Boolean multilinear polynomial is its coefficient function
on squarefree monomials. -/
abbrev OrdinaryBooleanPolynomial (n : ℕ) :=
  Finset (Fin n) → F2

def selectorHeadVertex {n : ℕ} (headIsParent : Bool)
    (parent child : Fin n) : Fin n :=
  if headIsParent then parent else child

def scoreAdd : Score → Score → Score
  | some a, some b => some (a + b)
  | _, _ => none

structure Delivery where
  st : State
  keep : Bool
  val : ℕ
  deriving Inhabited

abbrev Edge (n : ℕ) := Bool × Fin n

end P06ClauseTreeDP

namespace P06SelectorMobius

open MvPolynomial P06ClauseTreeDP

noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V]

def zeta (f : Finset V → F2) (s : Finset V) : F2 :=
  ∑ t ∈ s.powerset, f t

end
end P06SelectorMobius

namespace P06ClauseTreeDP
open P06SelectorMobius

variable {n : ℕ} (f : TopologicalForest n) (rank : Fin n ≃ Fin n) (v : Fin n)

/-- Child-indexed orientation coordinates, relative to arbitrary reference heads. -/
def edgeHead (active : Finset (Fin n)) (c : Fin n) (a : Bool) (p : Fin n) :=
  selectorHeadVertex (if c ∈ active then !a else a) p c

noncomputable def truth (P : Prop) : F2 := by
  classical
  exact if P then 1 else 0

/-- Original tree with all edges incident to the queried vertex oriented away
from it. The other coordinates are unchanged. -/
def queryHead (active : Finset (Fin n)) (c : Fin n) (a : Bool) (p : Fin n) :=
  if c = v then p else if p = v then c else edgeHead active c a p

def queryCovered (active : Finset (Fin n)) (u : Fin n) : Prop :=
  ∃ c a p, f.parent c = some (a,p) ∧ queryHead v active c a p = u

/-- The original first-uncovered-clause predicate, not a witness count. -/
def selected (active : Finset (Fin n)) : Prop :=
  ¬ queryCovered f v active v ∧ ∀ u, rank u < rank v → queryCovered f v active u

noncomputable def orderedQueryPolynomial : OrdinaryBooleanPolynomial n :=
  zeta fun active => truth (selected f rank v active)

def destination (u : Fin n) : Bool :=
  (f.parent u).any (fun e => e.2 == v) || (f.parent v).any (fun e => e.2 == u)

def queryPin (u : Fin n) : Option Bool :=
  if u = v then some true else if destination f v u || decide (rank v < rank u)
    then some false else none

def queryForest : TopologicalForest n where
  pin := queryPin f rank v
  parent := fun c => (f.parent c).filter fun e => c != v && e.2 != v
  children := fun p => (f.children p).filter fun e => e.2 != v && p != v
  child_parent := by
    intro p a c
    simp [f.child_parent,Option.filter_eq_some_iff]
  children_nodup := fun p => (f.children_nodup p).filter _
  child_before_parent := fun p a c h => f.child_before_parent p a c (List.mem_filter.mp h).1

noncomputable def orderedQueryDegree : Score :=
  selectorDegree (Finset.univ.filter fun t => orderedQueryPolynomial f rank v t ≠ 0)

end P06ClauseTreeDP

namespace P06ClauseTreeDP.Trace

variable {n : ℕ} (f : TopologicalForest n)

abbrev Table := State → Score
abbrev Cache (n : ℕ) := Vector Table n
abbrev Output (n : ℕ) := Vector Delivery n

/-- Eagerly evaluate all four entries. No chain of deferred table lookups. -/
def freeze (g : Table) : Table :=
  let a := g (false,false)
  let b := g (false,true)
  let c := g (true,false)
  let d := g (true,true)
  fun s => if s.1 then (if s.2 then d else c) else (if s.2 then b else a)

def combine (m : Cache n) (p : Table) (e : Edge n) : Table :=
  freeze (mergeTable e.1 p m[e.2.val])

def fill (m : Cache n) (v : Fin n) : Cache n :=
  let g := (f.children v).foldl (combine m) (initializeRoot (f.pin v))
  m.set v.val g

def tables : Cache n :=
  (List.finRange n).foldl (fill f) (Vector.replicate n default)

abbrev Step := State × State × Bool

def trials : List Step := states.flatMap fun p => states.flatMap fun c => [(p,c,false),(p,c,true)]

def matchesStep (a : Bool) (p c : Table) (q : State) (i : Step) : Bool :=
  let k := i.2.2
  let x := p i.1
  let y := c i.2.1
  x.isSome && y.isSome && edgeApply a k i.1 i.2.1 == some q &&
    some (x.getD 0 + y.getD 0 + edgeBonus k) == mergeEntry a p c q

def pick (a : Bool) (p c : Table) (q : State) : State × Delivery :=
  let i := (trials.find? (matchesStep a p c q)).getD default
  (i.1,⟨i.2.1,i.2.2,(c i.2.1).getD 0⟩)

def recover (m : Cache n) : List (Edge n) → Table → State → Output n → State × Output n
  | [], _, q, out => (q,out)
  | e :: es, p, q, out =>
    let rest := recover m es (combine m p e) q out
    let r := pick e.1 p m[e.2.val] rest.1
    (r.1,rest.2.set e.2.val r.2)

def visit (m : Cache n) (out : Output n) (v : Fin n) : Output n :=
  (recover m (f.children v) (initializeRoot (f.pin v)) out[v.val].st out).2

def rootChoice (g : Table) : Delivery :=
  let val := maxScore (g (false,true)) (g (true,true))
  ⟨(if g (false,true) = val then false else true,true), false, val.getD 0⟩

def descend (m : Cache n) : Output n :=
  (List.finRange n).reverse.foldl (visit f m)
    (Vector.ofFn fun v => rootChoice m[v.val])

def support (d : Output n) : Finset (Fin n) :=
  Finset.univ.filter fun v => d[v.val].keep

def best (m : Cache n) : Score :=
  (((List.finRange n).filter fun v => (f.parent v).isNone).map fun v =>
    maxScore (m[v.val] (false,true)) (m[v.val] (true,true))).foldl scoreAdd (some 0)

abbrev Result (n : ℕ) := Option (ℕ × Finset (Fin n))

def solve : Result n :=
  let m := tables f
  (best f m).map fun k => (k,support (descend f m))

variable (rank : Fin n ≃ Fin n) (v : Fin n)

def query := solve (queryForest f rank v)

/-! Unit-cost schedule. A block is one bounded-state operation (a four-entry
merge, a predecessor trial, a vertex initialization or a vector access/update)
or one adjacency visit. Charge the entire 32-slot trial list even if `find?`
stops early. The model counts indexed accesses and word arithmetic, not Lean
allocator behavior, arbitrary-precision bit complexity or costs internal to a
user-provided rank/adjacency oracle. -/

structure Meter (α : Type) where
  value : α
  work : ℕ

def sweep {α β : Type} (step : α → β → Meter α) : List β → α → Meter α
  | [], a => ⟨a,0⟩
  | x::xs, a =>
    let y := step a x
    let r := sweep step xs y.value
    ⟨r.value,y.work + r.work⟩

def measuredRecover (m : Cache n) :
    List (Edge n) → Table → State → Output n → Meter (State × Output n)
  | [], _, q, out => ⟨(q,out),0⟩
  | e::es,p,q,out =>
    let y := measuredRecover m es (combine m p e) q out
    let r := pick e.1 p m[e.2.val] y.value.1
    ⟨(r.1,y.value.2.set e.2.val r.2),y.work + (4 + trials.length)⟩

/-- The two scans both filter original adjacency lists to obtain query
children. Count the original input length, not just the surviving edges. -/
def forwardStep (m : Cache n) (u : Fin n) : Meter (Cache n) :=
  let g := queryForest f rank v
  let r := sweep (fun p e => ⟨combine m p e, 3⟩)
    (g.children u) (initializeRoot (g.pin u))
  ⟨m.set u.val r.value,8 + (f.children u).length + r.work⟩

def reverseStep (m : Cache n) (d : Output n) (u : Fin n) : Meter (Output n) :=
  let g := queryForest f rank v
  let r := measuredRecover m (g.children u) (initializeRoot (g.pin u)) d[u.val].st d
  ⟨r.value.2,8 + (f.children u).length + r.work⟩

/-- A charged run returns the same answer, including `none`. Reserve twelve
linear passes for index generation, cache allocation, root filtering/scoring,
seed construction, index reversal and support extraction. -/
def measured : Meter (Result n) :=
  let g := queryForest f rank v
  let xs := List.finRange n
  let a := sweep (forwardStep f rank v) xs (Vector.replicate n default)
  let b := sweep (reverseStep f rank v a.value) xs.reverse
    (Vector.ofFn fun u => rootChoice a.value[u.val])
  ⟨(best g a.value).map fun k => (k,support b.value), 12*n + a.work + b.work⟩

def allQueries : Meter (List (Result n)) :=
  let runs := (List.finRange n).map (measured f rank)
  ⟨runs.map Meter.value,(runs.map Meter.work).sum⟩

/-- Fixed-order degree and maximizing support for every vertex query, together
with the charged schedules for one query and for the whole forest. -/
def FixedOrderSelectorStatement : Prop :=
  ∀ {n : ℕ} (f : TopologicalForest n) (rank : Fin n ≃ Fin n),
    (∀ v : Fin n,
      (query f rank v).map Prod.fst = orderedQueryDegree f rank v ∧
      (∀ {k : ℕ} {t : Finset (Fin n)}, query f rank v = some (k,t) →
        orderedQueryPolynomial f rank v t = 1 ∧ t.card = k ∧
          orderedQueryDegree f rank v = some k) ∧
      (measured f rank v).value = query f rank v ∧
      (measured f rank v).work ≤ 85*n) ∧
    (allQueries f rank).value = (List.finRange n).map (query f rank) ∧
    (allQueries f rank).work ≤ 85*n*n

end P06ClauseTreeDP.Trace


