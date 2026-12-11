-- Prove2me | Definitions.hex_58.hex_6d.Def_DynApproxIdx_Main_NativeErrataQueueRawHandle
-- name    : DynApproxIdx_Main_NativeErrataQueueRawHandle
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T20:44:04.652276+00:00
-- url     : https://prove2.me/theorems/586d83ee-fd06-5ab7-9bf0-c05827556632
-- title:
--   Reserve and queue a raw errata handle
-- statement:
--   A physical routing span becomes a staged child with its original row references.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_bd.hex_b6.Def_DynApproxIdx_Main_NativeErrataReserveWords
import Definitions.hex_d0.hex_dc.Def_DynApproxIdx_Main_NativeErrataProjectHandleSpan
import Definitions.hex_a4.hex_5b.Def_DynApproxIdx_Main_NativeErrataQueuePayload

namespace DynApproxIdx.Main.NativeErrataQueueRawHandle
open RangeTree.RAM NativeNumericFormation
open NativeErrataQueuePayload (result)
open NativeErrataTaskStackIO (slot)
open NativeErrataResidentTaskStack (Resident)
open NativeErrataPushChildren (QueueAt)

def program := Cmd.seq NativeErrataReserveWords.program
  (.seq NativeErrataProjectHandleSpan.program NativeErrataQueuePayload.program)

structure Input (R frame cursor parent ranks queue : ℕ) (refs ids : List ℕ)
    (old : List Resident) (x : Resident) (s : NatState) : Prop where
  bounds : 128 ≤ frame ∧ frame+53 < R ∧ 128 ≤ cursor ∧ cursor+ids.length < R
  regs : s.mem 63=frame ∧ s.mem 9=ids.length ∧ s.mem (frame+52)=cursor
  cursorApart : (frame+52 < cursor ∨ cursor+ids.length ≤ frame+52) ∧
    (frame+52 < slot queue old.length ∨ slot queue (old.length+1) ≤ frame+52)
  outputsSeparate : slot queue (old.length+1) ≤ cursor ∨ cursor+ids.length ≤ slot queue old.length
  cursorBefore : frame+53 ≤ cursor
  project : ∀u,u.mem 60=cursor → u.mem (frame+52)=cursor+ids.length →
    (∀j,j≠60 → j≠frame+52 → u.mem j=s.mem j) → NativeErrataProjectHandle.Input R frame parent ranks cursor refs ids u
  emit : ∀v,v.mem 63=frame → v.mem 8=cursor → v.mem 9=ids.length →
    wordsAt v.mem cursor (NativeTagProjection.values refs ids) → v.mem (frame+52)=cursor+ids.length →
    (∀j,128 ≤ j → j≠frame+52 → (j < cursor ∨ cursor+ids.length ≤ j) → v.mem j=s.mem j) →
    NativeErrataQueuePayload.Input R frame queue old x v

def Spec : Prop :=
  (∀ (R frame cursor parent ranks queue : ℕ) (refs ids : List ℕ) (old : List Resident) (x : Resident) (s : NatState),
    Input R frame cursor parent ranks queue refs ids old x s →
    ∃ (cost : ℕ) (d : NatState),cost ≤ 3*ids.length+30 ∧ BEval R program s cost d ∧
      d.mem 63=frame ∧ d.mem (frame+52)=cursor+ids.length ∧
      wordsAt d.mem cursor (NativeTagProjection.values refs ids) ∧ QueueAt queue d (result old x) ∧
      d.mem (frame+51)=(result old x).length ∧ d.input=s.input ∧ d.output=s.output ∧
      ∀ j,128 ≤ j → j≠frame+51 → j≠frame+52 → (j < cursor ∨ cursor+ids.length ≤ j) →
        (j < slot queue old.length ∨ slot queue (old.length+1) ≤ j) → d.mem j=s.mem j) ∧ program.room
end DynApproxIdx.Main.NativeErrataQueueRawHandle


