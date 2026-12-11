-- Prove2me | Definitions.hex_78.hex_11.Def_DynApproxIdx_Main_NativeErrataPivotBucket
-- name    : DynApproxIdx_Main_NativeErrataPivotBucket
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T20:32:42.558945+00:00
-- url     : https://prove2.me/theorems/781138af-a7c3-5a67-8d99-404ff0de0a65
-- title:
--   Load the actual pivot rank window during catalog construction
-- statement:
--   After reading the physical subtree, the pivot loader recovers the bucket index, tag and contiguous rank references. It preserves the immutable routing layout.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_f1.hex_a0.Def_DynApproxIdx_Main_NativeErrataSubtreePivot
import Definitions.hex_ad.hex_2f.Def_DynApproxIdx_Main_NativeErrataBucketInput

namespace DynApproxIdx.Main.NativeErrataPivotBucket
open RangeTree.RAM
open RangeTree.RAM.Expr (reg)
open NativeNumericFormation (wordsAt)
open NativeErrataRoutingNode (Task)
open NativeErrataRoutingShape (Shape AtRank)
open WeightedGroups (Item Tree mass)

def program := Cmd.seq NativeErrataSubtreePivot.program
  (.seq (.set 40 (reg 3)) NativeErrataBucketInput.program)
def scratch := insert 40 (insert 41 NativeErrataBucketInput.scratch)

structure Input (R table start bank : ℕ) (bs : List Item) (ids : List ℕ) (t : Task) (tree : Tree) (s : NatState) : Prop where
  shape : Shape start bs t tree
  live : 0 < t.count
  nodeLo : 128 ≤ t.node
  nodeHi : t.endAt < R
  lowFit : t.low < R
  spans : 128 ≤ table ∧ 128 ≤ bank
  finite : table+3*bs.length < R ∧ bank+ids.length < R ∧ start+mass bs < R
  keys : ∀ b∈bs,b.1 < R
  massEq : ids.length=mass bs
  nodeAt : wordsAt s.mem t.node (NativeErrataRouting.image t.node tree)
  rows : wordsAt s.mem table (NativeErrataBuckets.records start bs)
  ranks : wordsAt s.mem bank ids
  regs : s.mem 3=table ∧ s.mem 10=t.low ∧ s.mem 12=t.node ∧ s.mem 42=start ∧ s.mem 43=bank

def Spec : Prop :=
  (∀ (R table start bank : ℕ) (bs : List Item) (ids : List ℕ) (t : Task) (tree : Tree) (s : NatState),
    Input R table start bank bs ids t tree s →
    ∃ (i : ℕ) (d : NatState),
      let entry:=bs[i]!
      let off:=mass (bs.take i)
      let group:=(ids.drop off).take entry.2
      i < bs.length ∧ AtRank start bs t i ∧ d.mem 41=i ∧
      BEval R program s 6 d ∧ d.mem 11=entry.1 ∧ d.mem 9=group.length ∧ d.mem 8=bank+off ∧
      wordsAt d.mem (bank+off) group ∧ group.length=entry.2 ∧ d.input=s.input ∧ d.output=s.output ∧
      ∀ j,j∉scratch → d.mem j=s.mem j) ∧ program.room
end DynApproxIdx.Main.NativeErrataPivotBucket


