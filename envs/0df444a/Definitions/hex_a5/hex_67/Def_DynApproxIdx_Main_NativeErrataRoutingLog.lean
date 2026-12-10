-- Prove2me | Definitions.hex_a5.hex_67.Def_DynApproxIdx_Main_NativeErrataRoutingLog
-- name    : DynApproxIdx_Main_NativeErrataRoutingLog
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T18:30:34.170209+00:00
-- url     : https://prove2.me/theorems/a567759a-96ca-589f-8376-b03894593fde
-- title:
--   Preserve the complete physical task traversal of a weighted routing tree
-- statement:
--   The native tree constructor leaves its breadth-first task records in the queue buffer. They cover every tree node and its bucket span.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_52.hex_d2.Def_DynApproxIdx_Main_NativeErrataRoutingBuild

namespace DynApproxIdx.Main.NativeErrataRoutingLog
open RangeTree.RAM WeightedGroups NativeErrataWeightSplit NativeErrataRoutingNode
open NativeErrataRoutingShape NativeErrataRouting NativeErrataRoutingBuild NativeNumericFormation

inductive Edge (start : ℕ) (bs : List Item) : Job → List Job → Prop where
  | leaf (t : Task) : t.count=0 → Edge start bs (t,.empty) []
  | fork (t : Task) (i : ℕ) (hi : i < bs.length) (l r : Tree) :
      AtRank start bs t i → Shape start bs (t.left i) l → Shape start bs (t.right i) r →
      Edge start bs (t,.node l bs[i] r) [(t.left i,l),(t.right i,r)]

inductive Visits (start : ℕ) (bs : List Item) : List Job → List Job → Prop where
  | done : Visits start bs [] []
  | step (h : Job) (qs children log : List Job) : Edge start bs h children →
      Visits start bs (qs++children) log → Visits start bs (h::qs) (h::log)

def jobs : Task → Tree → List Job
  | t,.empty => [(t,.empty)]
  | t,.node l key r =>
    let i:=t.low+(WeightedGroups.contents l).length
    (t,.node l key r)::(jobs (t.left i) l++jobs (t.right i) r)

def Spec : Prop :=
  (∀ (σ table start base node : ℕ) (bs : List Item) (s : NatState),
    let t:=rootTask bs node
    Safe (cap σ) table start base bs t → wordsAt s.mem table (NativeErrataBuckets.records start bs) →
    s.mem 3=table → s.mem 9=base → s.mem 11=bs.length → s.mem 12=node →
    ∃ (cost : ℕ) (d : NatState) (trace : List Job),cost ≤ 5+rate t*slots t ∧ BEval (cap σ) full s cost d ∧
      wordsAt d.mem node (image node (target bs)) ∧ d.mem 9=d.mem 13 ∧
      Visits start bs [(t,target bs)] trace ∧ trace.length=slots t ∧ trace.Perm (jobs t (target bs)) ∧
      wordsAt d.mem base (data trace) ∧ (∀j∈trace,Shape start bs j.1 j.2) ∧
      d.input=s.input ∧ d.output=s.output ∧
      ∀i,128 ≤ i → outside node (8*bs.length+4) i → outside base (extent t) i → d.mem i=s.mem i) ∧ full.room
end DynApproxIdx.Main.NativeErrataRoutingLog


