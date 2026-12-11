-- Prove2me | Definitions.hex_76.hex_85.Def_DynApproxIdx_Main_NativeErrataCorrectedHandle
-- name    : DynApproxIdx_Main_NativeErrataCorrectedHandle
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T20:35:49.642412+00:00
-- url     : https://prove2.me/theorems/768597c2-5f69-5f3f-8286-8aa5e5216e51
-- title:
--   Load a corrected rank span from the same raw routing handle
-- statement:
--   The subtree range uses corrected cumulative weights. A singleton uses the actual pivot index from the original routing, retaining the zero-width case.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_2f.hex_bd.Def_DynApproxIdx_Main_NativeErrataSubtreeRanks
import Definitions.hex_f6.hex_c8.Def_DynApproxIdx_Main_NativeErrataCallFrame

namespace DynApproxIdx.Main.NativeErrataCorrectedHandle
open RangeTree.RAM NativeNumericFormation
open NativeErrataSubtreeRanks (offset width)
open NativeErrataRoutingBuild (Job)
open WeightedGroups (Item mass)

def controls (pivot : Bool) : List ℕ := [if pivot then 40 else 3,42,43]
def program (pivot : Bool) := Cmd.seq (NativeErrataCallFrame.restore 42 (controls pivot))
  (if pivot then NativeErrataBucketInput.program else NativeErrataSubtreeRanks.program)

def Ready (pivot : Bool) (frame table start bank : ℕ) (u : NatState) : Prop :=
  u.mem 63=frame ∧ u.mem (if pivot then 40 else 3)=table ∧ u.mem 42=start ∧ u.mem 43=bank

def Frame (u v : NatState) := ∀ j,128 ≤ j → v.mem j=u.mem j

structure Input (pivot : Bool) (R frame table start bank : ℕ) (s : NatState) : Prop where
  bounds : 128 ≤ frame ∧ frame+45 < R
  ptr : s.mem 63=frame
  values : table < R ∧ start < R ∧ bank < R
  stored : wordsAt s.mem (frame+42) [table,start,bank]

def Spec : Prop :=
  (∀ (R frame table start bank logBase j : ℕ) (bs : List Item) (ids : List ℕ) (trace : List Job) (job : Job) (s : NatState),
    Input false R frame table start bank s →
    (∀u,Ready false frame table start bank u → Frame s u →
      NativeErrataSubtreeRanks.Input R table start bank logBase j bs ids trace job u) →
    let off:=offset bs job.1
    let n:=width bs job.1
    let group:=(ids.drop off).take n
    ∃ (cost : ℕ) (d : NatState),cost ≤ 12 ∧ BEval R (program false) s cost d ∧ d.mem 63=frame ∧
      d.mem 8=bank+off ∧ d.mem 9=n ∧ wordsAt d.mem (bank+off) group ∧ group.length=n ∧
      d.input=s.input ∧ d.output=s.output ∧ Frame s d) ∧
  (∀ (R frame table start bank i : ℕ) (bs : List Item) (ids : List ℕ) (s : NatState),
    Input true R frame table start bank s →
    (∀u,Ready true frame table start bank u → Frame s u → NativeErrataBucketInput.Input R table start bank i bs ids u) →
    let off:=mass (bs.take i)
    let n:=bs[i]!.2
    let group:=(ids.drop off).take n
    ∃ d,BEval R (program true) s 7 d ∧ d.mem 63=frame ∧ d.mem 8=bank+off ∧ d.mem 9=n ∧
      d.mem 11=bs[i]!.1 ∧ wordsAt d.mem (bank+off) group ∧ group.length=n ∧
      d.input=s.input ∧ d.output=s.output ∧ Frame s d) ∧
  ∀pivot,(program pivot).room
end DynApproxIdx.Main.NativeErrataCorrectedHandle


