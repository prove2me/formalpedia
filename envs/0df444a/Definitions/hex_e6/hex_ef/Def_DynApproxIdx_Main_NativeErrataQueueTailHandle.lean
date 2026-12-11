-- Prove2me | Definitions.hex_e6.hex_ef.Def_DynApproxIdx_Main_NativeErrataQueueTailHandle
-- name    : DynApproxIdx_Main_NativeErrataQueueTailHandle
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T20:45:02.769976+00:00
-- url     : https://prove2.me/theorems/e6ef5fde-a47a-52d1-8c09-3732f0247d52
-- title:
--   Materialize and queue an errata tail handle
-- statement:
--   The RAM reserves storage, clips each nonexhausted row, and queues the packed tail records.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_5e.hex_d7.Def_DynApproxIdx_Main_NativeErrataAllocatePayload
import Definitions.hex_f4.hex_9a.Def_DynApproxIdx_Main_NativeErrataTailOutputSpan
import Definitions.hex_a4.hex_5b.Def_DynApproxIdx_Main_NativeErrataQueuePayload

namespace DynApproxIdx.Main.NativeErrataQueueTailHandle
open RangeTree.RAM NativeNumericFormation
open NativeLexCatalogOrder (Key)
open NativePublishTerminalCatalog (Entry)
open NativeErrataPayloadInvoke (Header)
open NativeErrataAllocatePayload (Allocated limit)
open NativeErrataPackedGroup (contents Recorded)
open NativeErrataTailFilter (recipe semanticRows)
open NativeErrataQueuePayload (result)
open NativeErrataTaskStackIO (slot)
open NativeErrataResidentTaskStack (Resident)
open NativeErrataPushChildren (QueueAt)

def program (back : Bool) := Cmd.seq NativeErrataAllocatePayload.program
  (.seq (NativeErrataTailOutputSpan.program back) NativeErrataQueuePayload.program)

def Setup (frame : ℕ) (u v : NatState) : Prop :=
  ∀ j,j∉NativeErrataAllocatePayload.scratch → j≠frame+16 → j≠frame+17 → j≠frame+18 → j≠frame+20 →
    j≠frame+52 → v.mem j=u.mem j

structure Input (back : Bool) (R frame start ordered tag queue : ℕ) (h : Header) (ref : Key) (db : List Entry)
    (old : List Resident) (x : Resident) (I : NatState→Prop) (s : NatState) : Prop where
  frameFit : 128 ≤ frame ∧ frame+53 < R ∧ frame+53 ≤ start
  allocation : limit start db.length h.stride < R ∧ h.stride < R
  regs : s.mem 63=frame ∧ s.mem 9=db.length ∧ s.mem (frame+52)=start
  stored : wordsAt s.mem (frame+12) h.words
  queueBelow : slot queue (old.length+1) ≤ start
  cursorAway : frame+52 < slot queue old.length ∨ slot queue (old.length+1) ≤ frame+52
  scratchAway : frame+52 < h.scratch ∨ h.scratch+12 ≤ frame+52
  build : ∀u,u.mem 63=frame → u.mem 9=db.length →
    wordsAt u.mem (frame+12) (Allocated h start db.length).words → u.mem (frame+52)=limit start db.length h.stride →
    Setup frame s u → NativeErrataTailSpan.Input back R frame ordered tag (Allocated h start db.length) ref db I u
  emit : ∀u v,let cfg:=Allocated h start db.length
    let out:=contents (recipe back) db
    v.mem 63=frame → v.mem 8=cfg.links → v.mem 9=out.length →
    wordsAt v.mem cfg.links ((List.range out.length).map (NativeErrataDivergenceEntries.rowAt cfg.rows)) →
    v.mem (frame+52)=limit start db.length h.stride → Setup frame s u →
    (∀j,128 ≤ j → NativeErrataTransformDepthBucket.Apart j cfg.rows cfg.links cfg.vectors h.stride h.scratch db.length → v.mem j=u.mem j) →
    NativeErrataQueuePayload.Input R frame queue old x v

def Outside (frame start queue oldCount n : ℕ) (h : Header) (j : ℕ) :=
  j≠frame+16 ∧ j≠frame+17 ∧ j≠frame+18 ∧ j≠frame+20 ∧ j≠frame+51 ∧ j≠frame+52 ∧
  let cfg:=Allocated h start n
  NativeErrataTransformDepthBucket.Apart j cfg.rows cfg.links cfg.vectors h.stride h.scratch n ∧
  (j < slot queue oldCount ∨ slot queue (oldCount+1) ≤ j)

def Spec : Prop :=
  (∀ (back : Bool) (R frame start ordered tag queue : ℕ) (h : Header) (ref : Key) (db : List Entry)
    (old : List Resident) (x : Resident) (I : NatState→Prop) (s : NatState),
    Input back R frame start ordered tag queue h ref db old x I s →
    let cfg:=Allocated h start db.length
    let out:=contents (recipe back) db
    ∃ (cost : ℕ) (d : NatState),cost ≤ (3*(18*h.stride+64)+12)*db.length+51 ∧ BEval R (program back) s cost d ∧
      d.mem 63=frame ∧ d.mem (frame+52)=limit start db.length h.stride ∧
      QueueAt queue d (result old x) ∧ d.mem (frame+51)=(result old x).length ∧
      wordsAt d.mem cfg.links ((List.range out.length).map (NativeErrataDivergenceEntries.rowAt cfg.rows)) ∧
      (∀ (i : ℕ) (y : Entry) (f : NativeErrataPayload.Form),out[i]?=some (y,f) →
        Recorded back ref (recipe back) cfg.rows cfg.links cfg.vectors h.stride i y f d) ∧
      semanticRows back ref db = BatchedErrata.transform BatchedErrata.tails (db.map fun y=>(y.owner,y.key.text back)) ∧
      d.input=s.input ∧ d.output=s.output ∧
      (∀ j,128 ≤ j → Outside frame start queue old.length db.length h j → d.mem j=s.mem j)) ∧ ∀back,(program back).room
end DynApproxIdx.Main.NativeErrataQueueTailHandle


