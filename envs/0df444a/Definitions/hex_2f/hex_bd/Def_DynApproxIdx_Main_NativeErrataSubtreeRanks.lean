-- Prove2me | Definitions.hex_2f.hex_bd.Def_DynApproxIdx_Main_NativeErrataSubtreeRanks
-- name    : DynApproxIdx_Main_NativeErrataSubtreeRanks
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T18:33:05.237471+00:00
-- url     : https://prove2.me/theorems/2fbdbdd4-bece-5956-8fdd-57a8a996467a
-- title:
--   Read the rank range of a physical weighted routing subtree
-- statement:
--   The RAM reads the next task record and turns its range of weighted buckets into the corresponding interval of the selected rank bank.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_a5.hex_67.Def_DynApproxIdx_Main_NativeErrataRoutingLog
import Definitions.hex_ad.hex_2f.Def_DynApproxIdx_Main_NativeErrataBucketInput

namespace DynApproxIdx.Main.NativeErrataSubtreeRanks
open RangeTree.RAM
open RangeTree.RAM.Expr (reg)
open NativeErrataRoutingNode (Task firstBoundary lastBoundary)
open NativeErrataRoutingBuild (Job data loadTask)
open NativeErrataWeightSplit (prefixWeight)
open NativeNumericFormation (wordsAt)
open WeightedGroups (Item mass)

def load := Cmd.seq (.set 9 (reg 40+3*reg 41)) loadTask
def live := cmds [.set 7 firstBoundary,.set 8 lastBoundary,.set 9 (reg 8-reg 7),.set 8 (reg 43+(reg 7-reg 42))]
def empty := cmds [.set 9 0,.set 8 (reg 43)]
def select := Cmd.ifLt 0 (reg 11) live empty
def program := Cmd.seq load select
def scratch := ([7,8,9,10,11,12] : List ℕ).toFinset

def offset (bs : List Item) (t : Task) := if t.count=0 then 0 else mass (bs.take t.low)
def width (bs : List Item) (t : Task) := mass (bs.take (t.low+t.count))-mass (bs.take t.low)

structure Input (R table start bank queue i : ℕ) (bs : List Item) (ids : List ℕ) (log : List Job)
    (job : Job) (s : NatState) : Prop where
  spans : 128 ≤ table ∧ 128 ≤ bank ∧ 128 ≤ queue
  finite : table+3*bs.length < R ∧ bank+ids.length < R ∧ queue+3*log.length < R
  bounds : job.1.low+job.1.count ≤ bs.length ∧ job.1.node < R
  keys : ∀ b∈bs,b.1 < R
  massEq : ids.length=mass bs
  weights : start+mass bs < R
  job : log[i]?=some job
  queueAt : wordsAt s.mem queue (data log)
  tableAt : wordsAt s.mem table (NativeErrataBuckets.records start bs)
  bankAt : wordsAt s.mem bank ids
  registers : s.mem 3=table ∧ s.mem 40=queue ∧ s.mem 41=i ∧ s.mem 42=start ∧ s.mem 43=bank

def Spec : Prop :=
  (∀ (R table start bank queue i : ℕ) (bs : List Item) (ids : List ℕ) (log : List Job)
    (job : Job) (s : NatState),Input R table start bank queue i bs ids log job s →
    let group:=(ids.drop (offset bs job.1)).take (width bs job.1)
    ∃ (cost : ℕ) (d : NatState),cost ≤ 9 ∧ BEval R program s cost d ∧
      d.mem 8=bank+offset bs job.1 ∧ d.mem 9=group.length ∧ group.length=width bs job.1 ∧
      d.mem 10=job.1.low ∧ d.mem 11=job.1.count ∧ d.mem 12=job.1.node ∧
      wordsAt d.mem (bank+offset bs job.1) group ∧ d.input=s.input ∧ d.output=s.output ∧
      ∀ j,j∉scratch → d.mem j=s.mem j) ∧ program.room
end DynApproxIdx.Main.NativeErrataSubtreeRanks


