-- Prove2me | Definitions.hex_27.hex_b4.Def_DynApproxIdx_Main_NativeErrataStageRawHandle
-- name    : DynApproxIdx_Main_NativeErrataStageRawHandle
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T20:45:06.77216+00:00
-- url     : https://prove2.me/theorems/27b4e7c6-a246-5d01-8a62-68d06083c4b7
-- title:
--   Reserve a raw errata handle in its designated child queue
-- statement:
--   The RAM selects the appropriate child queue, gathers the actual rank-span references, and records the updated population.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_d4.hex_65.Def_DynApproxIdx_Main_NativeErrataStageQueue
import Definitions.hex_58.hex_6d.Def_DynApproxIdx_Main_NativeErrataQueueRawHandle

namespace DynApproxIdx.Main.NativeErrataStageRawHandle
open RangeTree.RAM
open NativeNumericFormation (wordsAt)
open NativeErrataTaskStackIO (slot)
open NativeErrataResidentTaskStack (Resident descriptor)
open NativeErrataQueuePayload (parameters result)
open NativeErrataPushChildren (QueueAt)

def program (offset : ℕ) := NativeErrataStageQueue.program offset NativeErrataQueueRawHandle.program

def Apart (frame offset cursor n queue oldCount j : ℕ) :=
  (j<frame+46 ∨ frame+52<j) ∧ j≠frame+offset+5 ∧
  (j<cursor ∨ cursor+n≤j) ∧ (j<slot queue oldCount ∨ slot queue (oldCount+1)≤j)

structure Input (R frame offset cursor parent ranks queue : ℕ) (refs ids : List ℕ)
    (old : List Resident) (x : Resident) (s : NatState) : Prop where
  limits : 128 ≤ frame ∧ frame+offset+6 < R ∧ frame+52 < R
  cursorBounds : frame+offset+6 ≤ cursor
  queueLow : 128 ≤ queue
  queueApart : frame+offset+5 < queue ∨ slot queue (old.length+1) ≤ frame+offset+5
  stagingAfter : 53 ≤ offset
  ptr : s.mem 63=frame
  config : wordsAt s.mem (frame+offset) (parameters (descriptor x) queue old.length)
  values : ∀j∈parameters (descriptor x) queue old.length,j<R
  total : (result old x).length<R
  decode : ∀ u,u.mem 63=frame → wordsAt u.mem (frame+46) (parameters (descriptor x) queue old.length) →
    NativeErrataStageQueue.Selection frame s u → NativeErrataQueueRawHandle.Input R frame cursor parent ranks queue refs ids old x u

def Spec : Prop :=
  (∀ (R frame offset cursor parent ranks queue : ℕ) (refs ids : List ℕ) (old : List Resident) (x : Resident) (s : NatState),
    Input R frame offset cursor parent ranks queue refs ids old x s →
    ∃ (cost : ℕ) (d : NatState),cost ≤ 3*ids.length+44 ∧ BEval R (program offset) s cost d ∧
      d.mem 63=frame ∧ d.mem (frame+52)=cursor+ids.length ∧
      wordsAt d.mem cursor (NativeTagProjection.values refs ids) ∧ QueueAt queue d (result old x) ∧
      d.mem (frame+offset+5)=(result old x).length ∧ d.input=s.input ∧ d.output=s.output ∧
      ∀j,128 ≤ j → Apart frame offset cursor ids.length queue old.length j → d.mem j=s.mem j) ∧
  ∀ offset,(program offset).room
end DynApproxIdx.Main.NativeErrataStageRawHandle


