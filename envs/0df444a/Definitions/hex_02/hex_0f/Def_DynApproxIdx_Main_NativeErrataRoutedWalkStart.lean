-- Prove2me | Definitions.hex_02.hex_0f.Def_DynApproxIdx_Main_NativeErrataRoutedWalkStart
-- name    : DynApproxIdx_Main_NativeErrataRoutedWalkStart
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T20:48:47.787843+00:00
-- url     : https://prove2.me/theorems/020f3871-5306-5317-9152-1240323bdd11
-- title:
--   Prepare the physical preorder traversal of a packed errata routing
-- statement:
--   The machine recovers the root address and physical job count, orders the task log by node address, and sets the exact traversal registers.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_cc.hex_a4.Def_DynApproxIdx_Main_NativeErrataDepthPassSetup
import Definitions.hex_2f.hex_58.Def_DynApproxIdx_Main_NativeErrataJobScatter
import Definitions.hex_ea.hex_8d.Def_DynApproxIdx_Main_NativeErrataCatalogVisit

namespace DynApproxIdx.Main.NativeErrataRoutedWalkStart
open RangeTree.RAM
open RangeTree.RAM.Expr (reg)
open NativeNumericFormation (wordsAt)
open NativePackedSymbolRouting (arenaEnd buckets projection queue nodes)
open NativeErrataRoutingBuild (Job data)
open NativeErrataRoutingLog (Visits jobs)
open NativeErrataRoutingShape (Shape)
open NativeErrataBucketPassStep (Cursor)
open NativeErrataCatalogVisit (layout)
open WeightedGroups (Item)

def localField (k : ℕ) := Expr.load (NativeErrataCallFrame.address k)
def logPtr := reg 6+36+7*localField 34
def logCount := 2*reg 44+1
def toScatter := cmds [
  .set 40 logPtr,.set 42 logCount,.set 43 (localField 38),.set 44 (.load (reg 40+2))]
def toWalk := cmds [.set 3 (reg 40),.set 40 (localField 38),.set 44 logCount]
def program := Cmd.seq NativeErrataDepthPassSetup.program
  (.seq toScatter (.seq NativeErrataJobScatter.program (.seq NativeErrataDepthPassSetup.program toWalk)))

def root (g n : ℕ) (bs : List Item) := (NativeErrataRoutingBuild.rootTask bs (nodes g n),NativeErrataRoutingBuild.target bs)
def ordered (g n : ℕ) (bs : List Item) := jobs (root g n bs).1 (root g n bs).2

structure Input (R frame g n bank dest : ℕ) (bs : List Item) (trace : List Job) (s : NatState) : Prop where
  limits : 128 ≤ frame ∧ frame+39 < R ∧ 128 ≤ g ∧ arenaEnd g n < R ∧ bank < R
  finite : trace.length=2*bs.length+1 ∧ trace.length<R
  destination : 128 ≤ dest ∧ dest+3*trace.length < R
  separate : queue g n+3*trace.length ≤ dest ∨ dest+3*trace.length ≤ queue g n
  immutable : ∀j∈[frame+32,frame+34,frame+38,g+13],j < dest ∨ dest+3*trace.length ≤ j
  indexed : s.mem 63=frame ∧ s.mem (frame+32)=g ∧ s.mem (frame+34)=n ∧ s.mem (frame+38)=dest ∧ s.mem (g+13)=bank
  traceValid : Visits (projection g n) bs [root g n bs] trace
  tracePerm : trace.Perm (ordered g n bs)
  recorded : wordsAt s.mem (queue g n) (data trace)
  queueFit : queue g n+3*trace.length < R
  fields : ∀j∈trace,j.1.low < R ∧ j.1.count < R ∧ j.1.node < R
  shape : Shape (projection g n) bs (root g n bs).1 (root g n bs).2

def Spec : Prop :=
  (∀ (R frame g n bank dest : ℕ) (bs : List Item) (trace : List Job) (s : NatState),
    Input R frame g n bank dest bs trace s →
    ∃ (cost : ℕ) (d : NatState),cost ≤ 10*trace.length+23 ∧ BEval R program s cost d ∧
      layout frame dest (buckets g n) (projection g n) bank 0 (ordered g n bs).length d ∧
      wordsAt d.mem dest (data (ordered g n bs)) ∧ d.input=s.input ∧ d.output=s.output ∧
      ∀ j,128 ≤ j → (j < dest ∨ dest+3*trace.length ≤ j) → d.mem j=s.mem j) ∧ program.room
end DynApproxIdx.Main.NativeErrataRoutedWalkStart


