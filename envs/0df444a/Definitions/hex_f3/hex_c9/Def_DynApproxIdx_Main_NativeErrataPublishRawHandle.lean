-- Prove2me | Definitions.hex_f3.hex_c9.Def_DynApproxIdx_Main_NativeErrataPublishRawHandle
-- name    : DynApproxIdx_Main_NativeErrataPublishRawHandle
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T20:48:37.1873+00:00
-- url     : https://prove2.me/theorems/f3c92413-aaf6-5ddf-887e-54697ca01745
-- title:
--   Stage a raw child and publish its catalog from the actual gathered span
-- statement:
--   The RAM shares the gathered references between the queued lower-budget child and its searchable catalog and owner postings.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_27.hex_b4.Def_DynApproxIdx_Main_NativeErrataStageRawHandle
import Definitions.hex_f1.hex_b4.Def_DynApproxIdx_Main_NativeErrataPublishAtCursor

namespace DynApproxIdx.Main.NativeErrataPublishRawHandle
open RangeTree.RAM
open NativeNumericFormation (wordsAt)
open NativeErrataTaskStackIO (slot)
open NativeErrataResidentTaskStack (Resident)
open NativeErrataQueuePayload (result)
open NativeErrataPushChildren (QueueAt)
open NativePublishTerminalCatalog (Entry untouched)
open NativeSortAndInstallTerminal (Parameters)
open IndexedErrata (positions)
open AnchorTerminalPostings (prefixLists outside)
open NativeCatalogLookup (rowsAt)

def sourceRegs : List ℕ := [38,39]
def saveInput (hold : ℕ) := Cmd.seq
  (.store (NativeErrataCallFrame.address hold) (.load (NativeErrataCallFrame.address 52)))
  (NativeErrataCallFrame.save (hold+1) [9])

def program (hold offset : ℕ) := Cmd.seq (saveInput hold)
  (.seq (NativeErrataStageRawHandle.program offset)
    (.seq (NativeErrataCallFrame.restore hold sourceRegs) NativeErrataPublishAtCursor.program))

def Updating (frame : ℕ) (a : Parameters) (prior : List ErrataBuckets.Entry) (n j : ℕ) :=
  j≠frame+24 ∧ untouched a.arena a.bank (NativeErrataPublishAtCursor.destination a prior) n j ∧
  outside a.arena a.origin a.side a.domain j

structure Input (back : Bool) (R frame hold offset cursor parent rank queue : ℕ) (refs ids : List ℕ)
    (prior : List ErrataBuckets.Entry) (xs : List Entry) (a : Parameters) (old : List Resident) (x : Resident) (s : NatState) : Prop where
  limits : 128 ≤ frame ∧ frame+hold+2 < R ∧ frame+52 < R ∧ 128 ≤ cursor ∧ cursor < R ∧ ids.length < R
  ready : s.mem 63=frame ∧ s.mem (frame+52)=cursor ∧ s.mem 9=ids.length
  carry : ∀j∈[frame+hold,frame+hold+1], NativeErrataStageRawHandle.Apart frame offset cursor ids.length queue old.length j
  queueLow : 128 ≤ queue
  project : ∀u,u.mem 63=frame → wordsAt u.mem (frame+hold) [cursor,ids.length] →
    (∀j,j<frame+hold ∨ frame+hold+2≤j → u.mem j=s.mem j) →
    NativeErrataStageRawHandle.Input R frame offset cursor parent rank queue refs ids old x u
  publish : ∀v,v.mem 63=frame → v.mem 38=cursor → v.mem 39=ids.length → v.mem (frame+52)=cursor+ids.length →
    wordsAt v.mem cursor (NativeTagProjection.values refs ids) → QueueAt queue v (result old x) →
    v.mem (frame+offset+5)=(result old x).length →
    (∀j,128 ≤ j → (j<frame+hold ∨ frame+hold+2≤j) →
      NativeErrataStageRawHandle.Apart frame offset cursor ids.length queue old.length j → v.mem j=s.mem j) →
    NativeErrataPublishAtCursor.Input back R frame cursor a prior xs v
  safe : ∀j,j=frame+52 ∨ j=frame+offset+5 ∨ (cursor≤j ∧ j<cursor+ids.length) ∨
    (queue≤j ∧ j<slot queue (result old x).length) → Updating frame a prior xs.length j

def Spec : Prop :=
  (∀ (back : Bool) (R frame hold offset cursor parent rank queue : ℕ) (refs ids : List ℕ)
    (prior : List ErrataBuckets.Entry) (xs : List Entry) (a : Parameters) (old : List Resident) (x : Resident) (s : NatState),
    Input back R frame hold offset cursor parent rank queue refs ids prior xs a old x s →
    ∃ (cost : ℕ) (d : NatState),cost ≤ 3*ids.length+14*xs.length+63 ∧ BEval R (program hold offset) s cost d ∧
      d.mem 63=frame ∧ d.mem (frame+52)=cursor+ids.length ∧
      d.mem (frame+offset+5)=(result old x).length ∧ QueueAt queue d (result old x) ∧
      wordsAt d.mem cursor (NativeTagProjection.values refs ids) ∧
      rowsAt (NativeErrataPublishAtCursor.destination a prior) (xs.map Entry.row) d.mem ∧
      prefixLists a.arena a.origin a.side a.domain d (fun i=>positions i 0 (prior++NativeBuildTerminalCatalog.abstractEntries back xs)) ∧
      d.mem (frame+24)=prior.length+xs.length ∧ d.input=s.input ∧ d.output=s.output ∧
      ∀j,128 ≤ j → (j<frame+hold ∨ frame+hold+2≤j) →
        NativeErrataStageRawHandle.Apart frame offset cursor ids.length queue old.length j →
        Updating frame a prior xs.length j → d.mem j=s.mem j) ∧
  ∀hold offset,(program hold offset).room
end DynApproxIdx.Main.NativeErrataPublishRawHandle


