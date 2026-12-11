-- Prove2me | Definitions.hex_a4.hex_5b.Def_DynApproxIdx_Main_NativeErrataQueuePayload
-- name    : DynApproxIdx_Main_NativeErrataQueuePayload
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T20:42:22.798105+00:00
-- url     : https://prove2.me/theorems/a45b172b-4abf-5bf4-accf-752be92e5035
-- title:
--   Record a nonempty physical payload as a pending catalog task
-- statement:
--   The command reads the real payload bank and count and appends the six-word task record to its staging queue. Empty payloads leave the queue unchanged.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_88.hex_0f.Def_DynApproxIdx_Main_NativeErrataPushChildren
import Definitions.hex_0a.hex_d0.Def_DynApproxIdx_Main_NativeErrataPruneCatalogTasks

namespace DynApproxIdx.Main.NativeErrataQueuePayload
open RangeTree.RAM NativeNumericFormation
open RangeTree.RAM.Expr (reg)
open NativeErrataTaskStackIO (Job fields slot layout push)
open NativeErrataResidentTaskStack (Resident descriptor)
open NativeErrataPushChildren (QueueAt)

def retain := cmds [.set 51 (reg 8),.set 52 (reg 9)]
def registers : List ℕ := [47,48,49,50,59,61]
def writeCount := Cmd.store (NativeErrataCallFrame.address 51) (reg 61)
def add := Cmd.seq retain (.seq (NativeErrataCallFrame.restore 46 registers) (.seq push writeCount))
def program := Cmd.ifLt 0 (reg 9) add .skip

def parameters (x : Job) (base count : ℕ) := [x.kind,x.budget,x.lowerReach,x.reach,base,count]
def result (old : List Resident) (x : Resident) := if (descriptor x).count=0 then old else old++[x]

structure Input (R frame queue : ℕ) (old : List Resident) (x : Resident) (s : NatState) : Prop where
  frameFit : 128 ≤ frame ∧ frame+52 < R
  queueFit : 128 ≤ queue ∧ slot queue (old.length+1) < R
  separate : slot queue (old.length+1) ≤ frame ∨ frame+52 ≤ queue
  pointers : s.mem 63=frame ∧ s.mem 8=x.table ∧ s.mem 9=(descriptor x).count
  values : ∀v∈(descriptor x).words,v < R
  config : wordsAt s.mem (frame+46) (parameters (descriptor x) queue old.length)
  oldReady : QueueAt queue s old

def Spec : Prop :=
  (∀ (R frame queue : ℕ) (old : List Resident) (x : Resident) (s : NatState),Input R frame queue old x s →
    ∃ (cost : ℕ) (d : NatState),cost ≤ 20 ∧ BEval R program s cost d ∧ d.mem 63=frame ∧
      QueueAt queue d (result old x) ∧ d.mem (frame+51)=(result old x).length ∧ d.input=s.input ∧ d.output=s.output ∧
      ∀ j,128 ≤ j → j≠frame+51 → (j < slot queue old.length ∨ slot queue (old.length+1) ≤ j) → d.mem j=s.mem j) ∧
  program.room
end DynApproxIdx.Main.NativeErrataQueuePayload


