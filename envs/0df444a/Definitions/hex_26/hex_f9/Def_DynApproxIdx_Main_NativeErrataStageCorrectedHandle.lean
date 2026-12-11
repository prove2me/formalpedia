-- Prove2me | Definitions.hex_26.hex_f9.Def_DynApproxIdx_Main_NativeErrataStageCorrectedHandle
-- name    : DynApproxIdx_Main_NativeErrataStageCorrectedHandle
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T20:48:38.281145+00:00
-- url     : https://prove2.me/theorems/26f976e9-0e90-516c-95ba-60ef288d6d29
-- title:
--   Stage a corrected errata subtree or pivot
-- statement:
--   The program selects a corrected payload from the original routing coordinates and appends its nonempty reference span to the designated queue.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_d4.hex_65.Def_DynApproxIdx_Main_NativeErrataStageQueue
import Definitions.hex_0f.hex_8c.Def_DynApproxIdx_Main_NativeErrataQueueCorrectedHandle

namespace DynApproxIdx.Main.NativeErrataStageCorrectedHandle
open RangeTree.RAM
open NativeNumericFormation (wordsAt)
open NativeErrataTaskStackIO (slot)
open NativeErrataResidentTaskStack (Resident descriptor)
open NativeErrataQueuePayload (parameters result)
open NativeErrataPushChildren (QueueAt)
open NativeErrataCorrectedHandle (Ready Frame)
open NativeErrataRoutingBuild (Job)
open NativeErrataSubtreeRanks (offset width)
open WeightedGroups (Item mass)
open NativeErrataStageQueue (Selection)

def program (stage : ℕ) (pivot : Bool) :=
  NativeErrataStageQueue.program stage (NativeErrataQueueCorrectedHandle.program pivot)

structure Input (R frame stage queue : ℕ) (old : List Resident) (x : Resident) (s : NatState) : Prop where
  limits : 128 ≤ frame ∧ frame+stage+6 < R ∧ frame+52 < R
  frameReg : s.mem 63=frame
  argsAt : wordsAt s.mem (frame+stage) (parameters (descriptor x) queue old.length)
  values : ∀j∈parameters (descriptor x) queue old.length,j<R
  total : (result old x).length<R
  queueLow : 128 ≤ queue
  separate : frame+stage+5 < queue ∨ slot queue (old.length+1) ≤ frame+stage+5

def Staged (frame stage queue : ℕ) (old : List Resident) (x : Resident) (s d : NatState) : Prop :=
  d.mem 63=frame ∧ QueueAt queue d (result old x) ∧ d.mem (frame+stage+5)=(result old x).length ∧
  d.input=s.input ∧ d.output=s.output ∧
  ∀ j,128 ≤ j → (j < frame+46 ∨ frame+52 ≤ j) → j≠frame+stage+5 →
    (j < slot queue old.length ∨ slot queue (old.length+1) ≤ j) → d.mem j=s.mem j

def Spec : Prop :=
  (∀ (R frame stage table start bank logBase j queue : ℕ) (bs : List Item) (ids : List ℕ) (trace : List Job)
    (job : Job) (old : List Resident) (x : Resident) (s : NatState),
    Input R frame stage queue old x s →
    (∀u,u.mem 63=frame → wordsAt u.mem (frame+46) (parameters (descriptor x) queue old.length) → Selection frame s u →
      NativeErrataCorrectedHandle.Input false R frame table start bank u ∧
      (∀v,Ready false frame table start bank v → Frame u v →
        NativeErrataSubtreeRanks.Input R table start bank logBase j bs ids trace job v) ∧
      (∀v,v.mem 63=frame → v.mem 8=bank+offset bs job.1 → v.mem 9=width bs job.1 → Frame u v →
        NativeErrataQueuePayload.Input R frame queue old x v)) →
    ∃ (cost : ℕ) (d : NatState),cost ≤ 46 ∧ BEval R (program stage false) s cost d ∧ Staged frame stage queue old x s d) ∧
  (∀ (R frame stage table start bank i queue : ℕ) (bs : List Item) (ids : List ℕ) (old : List Resident) (x : Resident) (s : NatState),
    Input R frame stage queue old x s →
    (∀u,u.mem 63=frame → wordsAt u.mem (frame+46) (parameters (descriptor x) queue old.length) → Selection frame s u →
      NativeErrataCorrectedHandle.Input true R frame table start bank u ∧
      (∀v,Ready true frame table start bank v → Frame u v →
        NativeErrataBucketInput.Input R table start bank i bs ids v) ∧
      (∀v,v.mem 63=frame → v.mem 8=bank+mass (bs.take i) → v.mem 9=bs[i]!.2 → Frame u v →
        NativeErrataQueuePayload.Input R frame queue old x v)) →
    ∃ (cost : ℕ) (d : NatState),cost ≤ 41 ∧ BEval R (program stage true) s cost d ∧ Staged frame stage queue old x s d) ∧
  ∀stage pivot,(program stage pivot).room
end DynApproxIdx.Main.NativeErrataStageCorrectedHandle


