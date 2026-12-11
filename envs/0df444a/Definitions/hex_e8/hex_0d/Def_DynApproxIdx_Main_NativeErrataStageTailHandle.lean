-- Prove2me | Definitions.hex_e8.hex_0d.Def_DynApproxIdx_Main_NativeErrataStageTailHandle
-- name    : DynApproxIdx_Main_NativeErrataStageTailHandle
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T20:50:49.639946+00:00
-- url     : https://prove2.me/theorems/e80db7d6-d16e-5256-b0b2-7e220ec7015b
-- title:
--   Materialize and stage an exact symbol-tail payload
-- statement:
--   The command packs the nonexhausted tails, enqueues the result in its designated child queue, and preserves earlier recorded rows and live disjoint data.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_d4.hex_65.Def_DynApproxIdx_Main_NativeErrataStageQueue
import Definitions.hex_e6.hex_ef.Def_DynApproxIdx_Main_NativeErrataQueueTailHandle

namespace DynApproxIdx.Main.NativeErrataStageTailHandle
open RangeTree.RAM
open NativeNumericFormation (wordsAt)
open NativeLexCatalogOrder (Key)
open NativePublishTerminalCatalog (Entry)
open NativeErrataPayloadInvoke (Header)
open NativeErrataAllocatePayload (Allocated limit)
open NativeErrataPackedGroup (contents Recorded)
open NativeErrataTailFilter (recipe semanticRows)
open NativeErrataTaskStackIO (slot)
open NativeErrataResidentTaskStack (Resident descriptor)
open NativeErrataQueuePayload (parameters result)
open NativeErrataPushChildren (QueueAt)

def program (back : Bool) (stage : ℕ) := NativeErrataStageQueue.program stage (NativeErrataQueueTailHandle.program back)

structure Input (back : Bool) (R frame stage start ordered tag queue : ℕ)
    (h : Header) (ref : Key) (db : List Entry) (old : List Resident) (x : Resident) (I : NatState→Prop) (s : NatState) : Prop where
  limits : 128 ≤ frame ∧ frame+stage+6 < R ∧ 53 ≤ stage ∧ frame+stage+6 ≤ start
  ptr : s.mem 63=frame
  config : wordsAt s.mem (frame+stage) (parameters (descriptor x) queue old.length)
  values : ∀j∈parameters (descriptor x) queue old.length,j<R
  total : (result old x).length<R
  queueLow : 128 ≤ queue
  separate : frame+stage+5 < queue ∨ slot queue (old.length+1) ≤ frame+stage+5
  input : ∀u,u.mem 63=frame → wordsAt u.mem (frame+46) (parameters (descriptor x) queue old.length) →
    NativeErrataStageQueue.Selection frame s u → NativeErrataQueueTailHandle.Input back R frame start ordered tag queue h ref db old x I u

def Spec : Prop :=
  (∀ (back : Bool) (R frame stage start ordered tag queue : ℕ) (h : Header) (ref : Key) (db : List Entry)
    (old : List Resident) (x : Resident) (I : NatState→Prop) (s : NatState),Input back R frame stage start ordered tag queue h ref db old x I s →
    let cfg:=Allocated h start db.length
    let out:=contents (recipe back) db
    ∃ (cost : ℕ) (d : NatState),cost ≤ (3*(18*h.stride+64)+12)*db.length+65 ∧ BEval R (program back stage) s cost d ∧
      d.mem 63=frame ∧ d.mem (frame+52)=limit start db.length h.stride ∧
      QueueAt queue d (result old x) ∧ d.mem (frame+stage+5)=(result old x).length ∧
      wordsAt d.mem cfg.links ((List.range out.length).map (NativeErrataDivergenceEntries.rowAt cfg.rows)) ∧
      (∀ (i : ℕ) (y : Entry) (f : NativeErrataPayload.Form),out[i]?=some (y,f) →
        Recorded back ref (recipe back) cfg.rows cfg.links cfg.vectors h.stride i y f d) ∧
      semanticRows back ref db = BatchedErrata.transform BatchedErrata.tails (db.map fun y=>(y.owner,y.key.text back)) ∧
      d.input=s.input ∧ d.output=s.output ∧
      (∀j,128 ≤ j → (j < frame+46 ∨ frame+52 ≤ j) → j≠frame+stage+5 →
        NativeErrataQueueTailHandle.Outside frame start queue old.length db.length h j → d.mem j=s.mem j)) ∧
  ∀back stage,(program back stage).room
end DynApproxIdx.Main.NativeErrataStageTailHandle


