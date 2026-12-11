-- Prove2me | Definitions.hex_2f.hex_58.Def_DynApproxIdx_Main_NativeErrataJobScatter
-- name    : DynApproxIdx_Main_NativeErrataJobScatter
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T20:32:50.781108+00:00
-- url     : https://prove2.me/theorems/2f58e84e-b716-555d-aed8-b6a1ca4ad545
-- title:
--   Recover the exact preorder job table from a physical routing log
-- statement:
--   A linear RAM scan scatters the breadth-first records to their dense preorder slots. The resulting array has the exact recursive construction order.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_17.hex_17.Def_DynApproxIdx_Main_NativeErrataJobScatterRow
import Definitions.hex_84.hex_4e.Def_DynApproxIdx_Main_NativeErrataJobOrder

namespace DynApproxIdx.Main.NativeErrataJobScatter
open RangeTree.RAM
open RangeTree.RAM.Expr (reg)
open NativeErrataRoutingBuild (Job data)
open NativeErrataJobScatterRow (position)
open NativeErrataJobOrder (center)
open NativeNumericFormation (wordsAt)

def iteration := Cmd.seq NativeErrataJobScatterRow.program (incr 41)
def loop := Cmd.whileLt (reg 41) (reg 42) iteration
def program := Cmd.seq (.set 41 0) loop
def scratch := insert 41 NativeErrataJobScatterRow.scratch
def Frame (dest n : ℕ) (s d : NatState) : Prop :=
  ∀ j,j∉scratch → (j < dest ∨ dest+3*n ≤ j) → d.mem j=s.mem j

structure Input (R queue dest root : ℕ) (log expected : List Job) (s : NatState) : Prop where
  queueLo : 128 ≤ queue
  queueHi : queue+3*log.length < R
  dstLo : 128 ≤ dest
  dstHi : dest+3*expected.length < R
  apart : queue+3*log.length ≤ dest ∨ dest+3*expected.length ≤ queue
  rootHi : root < R
  fields : ∀ x∈log,x.1.low < R ∧ x.1.count < R ∧ x.1.node < R
  shape : expected.map center=List.range' root expected.length 4
  perm : log.Perm expected
  queued : wordsAt s.mem queue (data log)
  registers : s.mem 40=queue ∧ s.mem 42=log.length ∧ s.mem 43=dest ∧ s.mem 44=root

def Spec : Prop :=
  (∀ (R queue dest root : ℕ) (log expected : List Job) (s : NatState),Input R queue dest root log expected s →
    ∃ (cost : ℕ) (d : NatState),cost ≤ 10*log.length+2 ∧ BEval R program s cost d ∧
      wordsAt d.mem dest (data expected) ∧ d.mem 41=log.length ∧ d.input=s.input ∧ d.output=s.output ∧
      Frame dest expected.length s d) ∧ program.room
end DynApproxIdx.Main.NativeErrataJobScatter


