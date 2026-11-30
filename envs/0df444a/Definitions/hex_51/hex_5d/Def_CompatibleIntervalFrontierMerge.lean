-- Prove2me | Definitions.hex_51.hex_5d.Def_CompatibleIntervalFrontierMerge
-- name    : CompatibleIntervalFrontierMerge
-- status  : Definition
-- author  : @hao jia
-- created : 2026-11-30T12:30:27.995617+00:00
-- url     : https://prove2.me/theorems/515d993e-56d4-59d3-bdaf-4a4540afc7db
-- title:
--   Bounded two-resource interval-DP frontier merge
-- statement:
--   Defines end-time order and the exact compatible prefix by non-overlap, coordinate-saturating shift/truncation, a recursive two-pointer merge, equal-key maximum collapse, and a head-first maximum-record scan over the reversed merged list. frontierMerge returns the output and a count of the indicated local operations. FullClaim states exact-frontier correctness, threshold equivalence for saturated inputs and unsaturated inputs within the caps, and the explicit 14*(input lengths+1) local bound. Frontier generation is excluded and the theorem remains open.
-- source:
--   MIG:circuit-sat.md, 2026-11-22 15:05 linear frontier merge; source commit 0f99ff2d152809bffabf2e6ee787db73f78a15b7

import Mathlib.Data.List.Basic
import Mathlib.Data.Nat.Basic

namespace CompatibleIntervalTwoResourceFrontierMerge

/-- A point stores the two nonnegative resource totals. -/
abbrev Point := ℕ × ℕ

structure Interval where
  start : ℕ
  finish : ℕ
  weight : Point

/-- Intervals are presented in nondecreasing finish-time order. -/
def EndOrdered (xs : List Interval) : Prop :=
  xs.Pairwise (fun a b => a.finish ≤ b.finish)

/-- The first `k` intervals, and only those intervals, are compatible with the
current interval under the usual half-open non-overlap convention. -/
def CompatiblePrefix (xs : List Interval) (current : Interval) (k : ℕ) : Prop :=
  k ≤ xs.length ∧
    (∀ i ∈ xs.take k, i.finish ≤ current.start) ∧
    (∀ i ∈ xs.drop k, current.start < i.finish)

/-- Componentwise domination, including equality. -/
def Dominates (p q : Point) : Prop := q.1 ≤ p.1 ∧ q.2 ≤ p.2

/-- A Pareto frontier stored in nondecreasing first-coordinate order. -/
def OrderedFrontier (xs : List Point) : Prop :=
  xs.Pairwise (fun p q => p.1 ≤ q.1) ∧
  (∀ p ∈ xs, ∀ q ∈ xs, p.1 < q.1 → q.2 < p.2) ∧
  (∀ p ∈ xs, ∀ q ∈ xs, p ≠ q → p.1 ≠ q.1)

/-- The represented monotone threshold-feasibility query. -/
def Represents (xs : List Point) (r s : ℕ) : Prop :=
  ∃ p ∈ xs, r ≤ p.1 ∧ s ≤ p.2

/-- Saturate coordinates at their inclusive resource caps. The returned count
is one input visit plus the two coordinate comparisons per point. -/
def truncateCount (A B : ℕ) : List Point → List Point × ℕ
  | [] => ([], 0)
  | p :: ps =>
      let (tail, steps) := truncateCount A B ps
      ((min A p.1, min B p.2) :: tail, steps + 3)

/-- Translate by the selected interval's nonnegative weights, then saturate.
The returned count includes the visit and both cap comparisons per point. -/
def shiftTruncateCount (A B : ℕ) (w : Point) : List Point → List Point × ℕ
  | [] => ([], 0)
  | p :: ps =>
      let q := (p.1 + w.1, p.2 + w.2)
      let (tail, steps) := shiftTruncateCount A B w ps
      ((min A q.1, min B q.2) :: tail, steps + 3)

/-- Standard recursive two-pointer merge of lists sorted by first coordinate.
Equal keys emit the left point first; ties are collapsed below. -/
def mergeByFirst : List Point → List Point → List Point × ℕ
  | [], ys => (ys, 0)
  | xs, [] => (xs, 0)
  | p :: ps, q :: qs =>
      if p.1 ≤ q.1 then
        let (out, steps) := mergeByFirst ps (q :: qs)
        (p :: out, steps + 1)
      else
        let (out, steps) := mergeByFirst (p :: ps) qs
        (q :: out, steps + 1)
termination_by xs ys => xs.length + ys.length
decreasing_by all_goals simp_wf



/-- Consume the remainder of one equal-first-coordinate run. The count is the
number of key comparisons performed. -/
def takeSame (x : ℕ) : List Point → List Point × List Point × ℕ
  | [] => ([], [], 0)
  | p :: ps =>
      if p.1 = x then
        let (same, rest, steps) := takeSame x ps
        (p :: same, rest, steps + 1)
      else
        ([], p :: ps, 1)

/-- Collapse each equal-key run to its largest second coordinate. Its step
count includes run comparisons, point visits, and the fold over equal keys. -/
def collapseEqual : ℕ → List Point → List Point × ℕ
  | 0, _ => ([], 0)
  | _ + 1, [] => ([], 0)
  | fuel + 1, p :: ps =>
      let (same, rest, compared) := takeSame p.1 ps
      let y := same.foldl (fun best q => max best q.2) p.2
      let (tail, steps) := collapseEqual fuel rest
      ((p.1, y) :: tail, steps + compared + 2 * same.length + 1)
termination_by fuel _ => fuel
decreasing_by all_goals simp_wf

/-- Scan a descending-key list from its head (largest key) toward its tail.
Keep a point precisely when its second coordinate strictly exceeds every
second coordinate already seen at larger keys. Returned points stay descending. -/
def scanRecords : List Point → Option ℕ → List Point × Option ℕ × ℕ
  | [], maximum => ([], maximum, 0)
  | p :: ps, maximum =>
      match maximum with
      | none =>
          let (tail, maxTail, steps) := scanRecords ps (some p.2)
          (p :: tail, maxTail, steps + 1)
      | some y =>
          let keep := y < p.2
          let (tail, maxTail, steps) :=
            scanRecords ps (some (max y p.2))
          (if keep then p :: tail else tail, maxTail, steps + 1)
structure MergeResult where
  output : List Point
  steps : ℕ

/-- Executable local frontier merge. Saturation and shifting preserve key order;
the two-pointer merge combines the sorted candidates; equal keys are collapsed;
then a head-first reverse record scan removes dominated points. `steps` counts
input visits and cap comparisons, merge comparisons, equal-key comparisons,
fold and length traversals, record checks, and both reversal traversals. -/
def frontierMerge (A B : ℕ) (w : Point)
    (skip compatiblePrefix : List Point) : MergeResult :=
  let (left, leftVisits) := truncateCount A B skip
  let (right, rightVisits) := shiftTruncateCount A B w compatiblePrefix
  let (merged, mergeComparisons) := mergeByFirst left right
  let (collapsed, collapseVisits) := collapseEqual merged.length merged
  let (keptDescending, _, recordChecks) :=
    scanRecords collapsed.reverse none
  { output := keptDescending.reverse
    steps := leftVisits + rightVisits + mergeComparisons + collapseVisits +
      recordChecks + merged.length + 2 * collapsed.length + 2 * keptDescending.length }


/-- The candidates for the skip/take recurrence, with coordinate saturation
at the inclusive thresholds rather than discarding over-cap points. -/
def candidates (A B : ℕ) (w : Point) (skip compatiblePrefix : List Point) :
    List Point :=
  (truncateCount A B skip).1 ++ (shiftTruncateCount A B w compatiblePrefix).1

/-- The untruncated skip and take branches. -/
def rawCandidates (w : Point) (skip compatiblePrefix : List Point) : List Point :=
  skip ++ compatiblePrefix.map (fun p => (p.1 + w.1, p.2 + w.2))

/-- The output is an ordered representative of precisely the maximal points
of the candidate union. -/
def IsExactFrontier (source output : List Point) : Prop :=
  OrderedFrontier output ∧
    (∀ p ∈ output, p ∈ source) ∧
    (∀ p ∈ source, ∃ q ∈ output, Dominates q p)

/-- The open correctness and explicit linear traversal-bound theorem for the
executable two-pointer merge and reverse scan. The compatible table is the DP
table at the end-time prefix defined by `CompatiblePrefix`; table generation
is outside this local cost bound. -/
def FullClaim : Prop :=
  ∀ (intervals : List Interval) (current : Interval) (k A B : ℕ)
    (skip compatibleTable : List Point),
    EndOrdered intervals →
    CompatiblePrefix intervals current k →
    OrderedFrontier skip →
    OrderedFrontier compatibleTable →
    let result := frontierMerge A B current.weight skip compatibleTable
    IsExactFrontier (candidates A B current.weight skip compatibleTable)
        result.output ∧
      (∀ r s, Represents result.output r s ↔
        Represents (candidates A B current.weight skip compatibleTable) r s) ∧
      (∀ r s, r ≤ A → s ≤ B →
        (Represents result.output r s ↔
          Represents (rawCandidates current.weight skip compatibleTable) r s)) ∧
      result.steps ≤ 14 * (skip.length + compatibleTable.length + 1)


end CompatibleIntervalTwoResourceFrontierMerge


