-- Prove2me | Definitions.hex_68.hex_f4.Def_DynApproxIdx_Main_RadixRangeTree
-- name    : DynApproxIdx_Main_RadixRangeTree
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-09T16:10:56.556944+00:00
-- url     : https://prove2.me/theorems/68f4b959-9f6c-5637-aff9-a7cdc0b83222
-- title:
--   Range-tree construction by compressed-coordinate radix distribution
-- statement:
--   Each point has one record per ancestor in the primary search tree. The lexicographic keys are the integer node identifier and the compressed y-rank. Generate the records in y-rank order, then distribute them stably into the node buckets. Each resulting bucket supplies the sorted leaves of a secondary search tree. The bounded register code stores both coordinate orders, inverse ranks and live-node metadata.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, §8.1, p. 44 (PDF p. 46), lines 1778–1787 and Fact 8.3. https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf

import Definitions.hex_8a.hex_77.Def_DynApproxIdx_Main_RangeTreeProgram

namespace DynApproxIdx.Main.RangeTree.Radix
def byKey {α : Type} (key : α → ℕ) (xs : List α) := xs.mergeSort (fun a b => decide (key a ≤ key b))

def yStream (pts : Points) := byKey (fun i => (point pts i).2.1) (xOrder pts)

def bucketID (pts : Points) (l i : ℕ) := (xOrder pts).idxOf i / 2^l


end DynApproxIdx.Main.RangeTree.Radix
namespace DynApproxIdx.Main.RangeTree.RAM
open DynApproxIdx.Main.RangeTree.RAM.Expr (reg)

private abbrev array (f j : Expr) := table f 0 0 j
private abbrev assignArray (f j v : Expr) := setTable f 0 0 j v

/-- Preserve the x-order and the original x-coordinates. Each rank becomes a
record whose sorting key is the original y-coordinate of its point. -/
def prepareYSort : Cmd :=
  cmds [forUp 5 0 (reg 4) (cmds [
    .set 20 (array (reg 7) (reg 5)),
    assignArray 16 (reg 5) (reg 20),
    assignArray 17 (reg 5) (array 0 (reg 5)),
    assignArray 18 (reg 5) (array 1 (reg 20))]),
    forUp 5 0 (reg 4) (cmds [
      assignArray 0 (reg 5) (array 18 (reg 5)),
      assignArray 7 (reg 5) (reg 5)])]

def restoreX : Cmd :=
  forUp 5 0 (reg 4) (cmds [assignArray 0 (reg 5) (array 17 (reg 5)),
    assignArray 2 (array 16 (reg 5)) (reg 5)])

/-- The scan position is the compressed y-rank. Append its identifier to
the integer bucket indexed by its primary node. Stable appends are the
most-significant-digit pass on (node ID, y-rank). -/
def scatterPoint : Cmd :=
  cmds [.set 20 (array (reg 7) (reg 5)),
    .set 13 (reg 20 / reg 8),
    .set 15 (array 19 (reg 13)),
    setTable 3 (reg 12) (reg 13) (reg 15) (array 16 (reg 20)),
    assignArray 19 (reg 13) (reg 15+1)]

def buildRadixLevel : Cmd :=
  cmds [.set 22 ((reg 4+reg 8-1)/reg 8),
    forUp 13 0 (reg 22) (assignArray 19 (reg 13) 0),
    forUp 5 0 (reg 4) scatterPoint,
    forUp 13 0 (reg 22) (cmds [
      .set 14 (array 19 (reg 13)), initializeCatalog])]

def buildRadixLevels : Cmd :=
  cmds [.set 8 1, .set 12 0, .set 21 1,
    .whileLt 0 (reg 21) (cmds [buildRadixLevel,
      .ifLt (reg 8) (reg 4) (cmds [.set 8 (2*reg 8), incr 12]) (.set 21 0)])]

def radixBuild : Cmd := cmds [inputArrays,sortX,prepareYSort,sortX,restoreX,buildRadixLevels]
end DynApproxIdx.Main.RangeTree.RAM
namespace DynApproxIdx.Main.RangeTree.RAM
open DynBrooks

def succID (ids : List ℕ) (j : ℕ) := (ids[j+1]?.map Nat.succ).getD 0

/-- The scan position is the compressed y-rank. Equal y's are ordered by x-rank. -/
def OrderedXY (pts : Points) (s : NatState) : Prop :=
  s.mem 4 = pts.length ∧ (s.mem 7 = 7 ∨ s.mem 7 = 8) ∧ s.input = [] ∧ s.output = [] ∧
  (∀ i < pts.length, s.mem (addr 0 0 0 i) = (point pts i).1 ∧ s.mem (addr 1 0 0 i) = (point pts i).2.1) ∧
  (∀ r i, (xOrder pts)[r]? = some i → s.mem (addr 2 0 0 i) = r ∧ s.mem (addr 16 0 0 r) = i) ∧
  ∀ j i, (Radix.yStream pts)[j]? = some i →
    s.mem (addr (s.mem 7) 0 0 j) = (xOrder pts).idxOf i

abbrev ySetup := cmds [prepareYSort,sortX,restoreX]

def YSetupTrace : Prop := ∃ C : ℕ, ∀ pts σ, BoundedWords (pointWords pts) σ →
  ∀ s, SortedInput pts s →
    BRun (cap σ) ySetup s (C*(pts.length+1)*H pts.length) (OrderedXY pts)

/-- Layout using the stable distribution buckets as the secondary lists. -/
def BucketLayout (m : ℕ → ℕ) (pts : Points) : Prop :=
  m 4 = pts.length ∧
  (∀ i < pts.length, m (addr 0 0 0 i) = (point pts i).1 ∧ m (addr 1 0 0 i) = (point pts i).2.1) ∧
  (∀ r i, (xOrder pts)[r]? = some i → m (addr 2 0 0 i) = r) ∧
  ∀ l ≤ height pts.length, ∀ b, b*2^l < pts.length →
    let ids := (Radix.yStream pts).filter (fun i => decide (Radix.bucketID pts l i = b))
    (∀ j i, ids[j]? = some i →
      m (addr 3 l b j) = i ∧ m (addr 4 l b i) = j ∧
      m (addr 5 l b j) = succID ids j) ∧
    ∀ k ≤ l, ∀ r, r*2^k < ids.length → m (addr 6 l b (Nat.pair k r)) = 1

def BucketTrace : Prop := ∃ C : ℕ, ∀ pts σ, BoundedWords (pointWords pts) σ →
  ∀ s, OrderedXY pts s → BRun (cap σ) buildRadixLevels s (C*(pts.length+1)*H pts.length)
    (fun t => t.input = [] ∧ BucketLayout t.mem pts)

def radixProgram := radixBuild.emit.code 0


end DynApproxIdx.Main.RangeTree.RAM


