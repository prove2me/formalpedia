-- Prove2me | Definitions.hex_42.hex_11.Def_Def_OrderedConvexHullExactSlope
-- name    : Def_OrderedConvexHullExactSlope
-- status  : Definition
-- author  : @hao jia
-- created : 2026-11-30T14:58:57.289128+00:00
-- url     : https://prove2.me/theorems/421163fc-b202-5f86-8a4e-d82c2c48f15e
-- title:
--   Exact integer hull, binary search, segmentation and binomial-prefix inputs
-- statement:
--   Def.lean gives executable orientation and rational-slope comparisons by integer cross-products, a newest-first upper hull with concrete pop operations, a binary minimum-slope search, component resets, witness-pair tracking, and a fixed conservative operation charge attached to these actual loops. It defines the binomial prefix A, the allowed-count prefix T and the input-to-point mapping. Claim states validity of those points and the global optimum and operation bound for all valid point arrays. Preprocessing is excluded from the operation count. Equal start-x rows arising from arbitrary zero denominator weights require separate compression and are not included in this strictly increasing-x theorem. No proof is supplied.
-- source:
--   P02:333, event P02:v2:20261129T114645Z:01, fixed GitLab commit 9aedc3e9ecd183d23c7b6b5fc1ba18b9a4ba30b4; P02:334 is related zero-weight generalization but is not asserted here.

import Mathlib.Data.Int.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Choose.Basic

namespace OrderedConvexHullExactSlope

structure Point where
  x : Int
  y : Int
  deriving Inhabited, Repr

/-- Each row supplies one possible block start P and one block end Q.
A reset starts a new component, so pairs cannot cross it. -/
structure Row where
  p : Point
  q : Point
  reset : Bool
  deriving Inhabited, Repr

structure Entry where
  index : Nat
  point : Point
  deriving Inhabited, Repr

def rowAt (rows : Array Row) (i : Nat) : Row := (rows[i]?).getD default

def slopeLE (p q p' q' : Point) : Bool :=
  (q.y - p.y) * (q'.x - p'.x) ≤ (q'.y - p'.y) * (q.x - p.x)

def orientation (a b c : Point) : Int :=
  (b.x - a.x) * (c.y - a.y) - (b.y - a.y) * (c.x - a.x)

/-- The list is newest-first. Each pop performs an orientation test; the
second component overcounts its integer operations by a fixed constant. -/
def addUpper : Nat → Entry → List Entry → List Entry × Nat
  | 0, entry, hull => (entry :: hull, 16)
  | fuel + 1, entry, b :: a :: tail =>
      if 0 ≤ orientation a.point b.point entry.point then
        let (h, count) := addUpper fuel entry (a :: tail)
        (h, count + 16)
      else (entry :: b :: a :: tail, 16)
  | _ + 1, entry, hull => (entry :: hull, 16)

/-- Binary search for the least slope to Q along the upper hull, which is
provided in increasing x order. -/
def minSlopeIndex (hull : Array Entry) (q : Point) : Nat → Nat → Nat → Nat × Nat
  | 0, lo, _ => (lo, 16)
  | fuel + 1, lo, hi =>
      if lo < hi then
        let mid := (lo + hi) / 2
        let a := ((hull[mid]?).getD default).point
        let b := ((hull[mid + 1]?).getD default).point
        let (result, count) := if slopeLE a q b q then
          minSlopeIndex hull q fuel lo mid
        else
          minSlopeIndex hull q fuel (mid + 1) hi
        (result, count + 16)
      else (lo, 16)

structure ScanState where
  hull : List Entry
  best : Option (Nat × Nat)
  integerOps : Nat
  deriving Inhabited

/-- The complete scan inserts the current start before querying its end,
clears the hull at component boundaries, and retains an actual witness pair.
Only integer arithmetic is charged; input preprocessing and cost evaluation
are outside the operation counter. -/
def scan (rows : Array Row) : ScanState :=
  (List.range rows.size).foldl (fun state j =>
    let row := rowAt rows j
    let prior := if row.reset then [] else state.hull
    let (updated, pushOps) := addUpper (rows.size + 1) ⟨j, row.p⟩ prior
    let sorted := updated.reverse.toArray
    let (pos, queryOps) := minSlopeIndex sorted row.q
      (Nat.log2 (rows.size + 1) + 1) 0 (sorted.size - 1)
    let first := ((sorted[pos]?).getD default).index
    let best := match state.best with
      | none => some (first, j)
      | some (iOld, jOld) =>
          let pOld := (rowAt rows iOld).p
          let qOld := (rowAt rows jOld).q
          if slopeLE (rowAt rows first).p row.q pOld qOld then
            some (first, j)
          else some (iOld, jOld)
    { hull := updated, best := best,
      integerOps := state.integerOps + pushOps + queryOps + 32 })
    ⟨[], none, 0⟩

/-- A legal block starts no later than it ends and does not cross a reset. -/
def Eligible (rows : Array Row) (i j : Nat) : Prop :=
  i < rows.size ∧ j < rows.size ∧ i ≤ j ∧
    ∀ k, i < k → k ≤ j → (rowAt rows k).reset = false

/-- Within each component the start x coordinates strictly increase, and each
end lies strictly to the right of its own start. -/
def ValidRows (rows : Array Row) : Prop :=
  (∀ j, j < rows.size → (rowAt rows j).p.x < (rowAt rows j).q.x) ∧
  (∀ i j, i < j → Eligible rows i j → (rowAt rows i).p.x < (rowAt rows j).p.x)

/-- Source specialization: A(k)=Σ_{0≤j≤min(k,q)} binom(q,j) and
T(k)=Σ_{v∈W,v≤k} binom(M,v). Inputs are preprocessed into points. -/
def AThrough (q k : Nat) : Nat :=
  ((List.range (min (q + 1) (k + 1))).map (Nat.choose q)).sum

def TBefore (M : Nat) (weights : List Nat) (a : Nat) : Nat :=
  ((weights.filter (fun v => v < a)).map (Nat.choose M)).sum

def CountInputValid (M q : Nat) (weights : List Nat) : Prop :=
  q ≤ M ∧ weights.Pairwise (· < ·) ∧ ∀ v ∈ weights, v ≤ M

def countsRows (M q : Nat) (weights : List Nat) : Array Row :=
  let h := M - q
  ((List.range weights.length).map fun j =>
    let a := (weights[j]?).getD 0
    let before := TBefore M weights a
    let previous := (weights[j - 1]?).getD 0
    let startY := if a ≤ h then 0 else AThrough q (a - h - 1)
    ⟨⟨before, startY⟩, ⟨before + Nat.choose M a, AThrough q a⟩,
      j = 0 || h + 1 < a - previous⟩).toArray

def Claim : Prop :=
  (∀ M q weights, CountInputValid M q weights → ValidRows (countsRows M q weights)) ∧
  ∀ rows : Array Row, ValidRows rows →
    let result := scan rows
    (rows.size = 0 → result.best = none) ∧
    (0 < rows.size → ∃ i j, result.best = some (i, j) ∧ Eligible rows i j ∧
      ∀ a b, Eligible rows a b →
        slopeLE (rowAt rows i).p (rowAt rows j).q
          (rowAt rows a).p (rowAt rows b).q = true) ∧
    result.integerOps ≤ 80 * (rows.size + 1) * (Nat.log2 (rows.size + 1) + 1)

end OrderedConvexHullExactSlope


