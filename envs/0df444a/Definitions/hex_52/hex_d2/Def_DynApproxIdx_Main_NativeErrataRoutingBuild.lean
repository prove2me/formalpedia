-- Prove2me | Definitions.hex_52.hex_d2.Def_DynApproxIdx_Main_NativeErrataRoutingBuild
-- name    : DynApproxIdx_Main_NativeErrataRoutingBuild
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T17:38:38.42995+00:00
-- url     : https://prove2.me/theorems/52d2c4ae-145b-5db2-b86f-9f93f1b02371
-- title:
--   Build the complete serialized weighted errata routing tree
-- statement:
--   The RAM seeds a queue with the full bucket interval and builds the exact immutable routing image used by queries. Construction takes logarithmic work per tree node and uses a linear-size queue and tree region.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Static errata terminal catalogs and weighted group routing.

import Definitions.hex_d9.hex_e4.Def_DynApproxIdx_Main_NativeErrataRoutingShape

namespace DynApproxIdx.Main.NativeErrataRoutingBuild
open RangeTree.RAM WeightedGroups NativeErrataWeightSplit NativeErrataRoutingNode NativeErrataRouting NativeErrataRoutingShape SignatureArena NativeNumericFormation
open RangeTree.RAM.Expr (reg)

abbrev Job := Task × Tree

def loadTask := cmds [.set 10 (cell 9 0),.set 11 (cell 9 1),.set 12 (cell 9 2)]
def pop := Cmd.set 9 (reg 9+3)
def iteration := Cmd.seq loadTask (.seq NativeErrataRoutingNode.step pop)
def program := Cmd.whileLt (reg 9) (reg 13) iteration

def data (tasks : List Job) := tasks.flatMap (fun x=>x.1.words)
def remaining (tasks : List Job) := (tasks.map (fun x=>2*x.1.count+1)).sum
def slots (root : Task) := 2*root.count+1
def extent (root : Task) := 3*(slots root+2)
def inside (t : Task) (p : ℕ) := t.node  ≤  p ∧ p < t.endAt
def disjoint (t u : Task) := t.endAt  ≤  u.node ∨ u.endAt  ≤  t.node

def GoalImage (root : Job) := image root.1.node root.2

def Fragment (root job : Job) := root.1.node  ≤  job.1.node ∧ job.1.endAt  ≤  root.1.endAt ∧
  ∀ i, i < (GoalImage job).length → (GoalImage root)[job.1.node-root.1.node+i]! = (GoalImage job)[i]!

def Safe (R table start base : ℕ) (bs : List Item) (t : Task) : Prop :=
  128 ≤ table ∧ table+3*bs.length < R ∧ prefixWeight start bs bs.length < R ∧
  (∀ b∈bs,b.1 < R ∧ 0 < b.2) ∧ 128 ≤ t.node ∧ t.endAt < R ∧ 128 ≤ base ∧ base+extent t < R ∧
  (table+3*bs.length ≤ t.node ∨ t.endAt ≤ table) ∧ (table+3*bs.length ≤ base ∨ base+extent t ≤ table) ∧
  (t.endAt ≤ base ∨ base+extent t ≤ t.node)

structure State (table start base : ℕ) (bs : List Item) (root : Job) (steps : ℕ) (qs : List Job) (s : NatState) : Prop where
  selectors : s.mem 3=table ∧ s.mem 9=base+3*steps ∧ s.mem 13=base+3*(steps+qs.length)
  buckets : wordsAt s.mem table (NativeErrataBuckets.records start bs)
  queue : wordsAt s.mem (base+3*steps) (data qs)
  weights : steps+remaining qs=slots root.1
  shapes : ∀j∈qs,Shape start bs j.1 j.2
  fragments : ∀j∈qs,Fragment root j
  separation : qs.Pairwise (fun a b=>disjoint a.1 b.1)
  written : ∀ i,i < (GoalImage root).length → (∀ j∈qs,¬inside j.1 (root.1.node+i)) →
    s.mem (root.1.node+i)=(GoalImage root)[i]!

def rate (t : Task) := 26+8*Nat.clog 2 (t.count+1)

def seed := Cmd.seq (emitFields 9 0 [0,reg 11,reg 12]) (.set 13 (reg 9+3))
def full := Cmd.seq seed program

def rootTask (bs : List Item) (node : ℕ) : Task := ⟨0,bs.length,node⟩
def target (bs : List Item) := build (Nat.log 2 (mass bs)+1) bs

def Spec := (∀ (σ table start base : ℕ) (bs : List Item) (root : Job) (s : NatState),
    Safe (cap σ) table start base bs root.1 → Shape start bs root.1 root.2 → State table start base bs root 0 [root] s →
    ∃ (cost : ℕ) (d : NatState),cost  ≤  1+rate root.1*slots root.1 ∧ BEval (cap σ) program s cost d ∧
      wordsAt d.mem root.1.node (GoalImage root) ∧ d.mem 9=d.mem 13 ∧ d.input=s.input ∧ d.output=s.output ∧
      ∀i,128 ≤ i → outside root.1.node (8*root.1.count+4) i → outside base (extent root.1) i → d.mem i=s.mem i) ∧ program.room ∧
  (∀ (σ table start base node : ℕ) (bs : List Item) (s : NatState),
    let t:=rootTask bs node
    Safe (cap σ) table start base bs t → wordsAt s.mem table (NativeErrataBuckets.records start bs) →
    s.mem 3=table → s.mem 9=base → s.mem 11=bs.length → s.mem 12=node →
    ∃ (cost : ℕ) (d : NatState),cost ≤ 5+rate t*slots t ∧ BEval (cap σ) full s cost d ∧
      wordsAt d.mem node (image node (target bs)) ∧ d.mem 9=d.mem 13 ∧ d.input=s.input ∧ d.output=s.output ∧
      ∀i,128 ≤ i → outside node (8*bs.length+4) i → outside base (extent t) i → d.mem i=s.mem i) ∧ full.room
end DynApproxIdx.Main.NativeErrataRoutingBuild


