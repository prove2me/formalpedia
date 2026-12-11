-- Prove2me | Definitions.hex_82.hex_3a.Def_DynApproxIdx_Main_NativeErrataPublishSuffix
-- name    : DynApproxIdx_Main_NativeErrataPublishSuffix
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T21:17:02.009155+00:00
-- url     : https://prove2.me/theorems/823a6835-710b-587f-b4b1-f54eb3420102
-- title:
--   Publish the actual packed suffix catalog
-- statement:
--   The machine reads the installed suffix descriptor bank and its size and publishes the searchable rows and owner postings at the global cursor.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_f1.hex_b4.Def_DynApproxIdx_Main_NativeErrataPublishAtCursor

namespace DynApproxIdx.Main.NativeErrataPublishSuffix
open RangeTree.RAM
open NativeNumericFormation (wordsAt)
open NativePublishTerminalCatalog (Entry untouched)
open NativeSortAndInstallTerminal (Parameters)
open NativeCatalogLookup (rowsAt)
open AnchorTerminalPostings (prefixLists outside)
open IndexedErrata (positions)

def prepare := Cmd.seq (NativeErrataCallFrame.restore 41 [38]) (NativeErrataCallFrame.restore 34 [39])
def program := Cmd.seq prepare NativeErrataPublishAtCursor.program

structure Input (back : Bool) (R frame input : ℕ) (a : Parameters) (prior : List ErrataBuckets.Entry)
    (xs : List Entry) (s : NatState) : Prop where
  limits : 128 ≤ frame ∧ frame+42<R ∧ input<R ∧ xs.length<R
  frameReg : s.mem 63=frame
  source : s.mem (frame+41)=input ∧ s.mem (frame+34)=xs.length
  decode : ∀u,u.mem 63=frame → u.mem 38=input → u.mem 39=xs.length →
    (∀j,128 ≤ j → u.mem j=s.mem j) → NativeErrataPublishAtCursor.Input back R frame input a prior xs u

def Spec : Prop :=
  (∀ (back : Bool) (R frame input : ℕ) (a : Parameters) (prior : List ErrataBuckets.Entry) (xs : List Entry) (s : NatState),
    Input back R frame input a prior xs s →
    ∃ d,BEval R program s (14*xs.length+17) d ∧ d.mem 63=frame ∧
      rowsAt (NativeErrataPublishAtCursor.destination a prior) (xs.map Entry.row) d.mem ∧
      prefixLists a.arena a.origin a.side a.domain d (fun i=>positions i 0 (prior++NativeBuildTerminalCatalog.abstractEntries back xs)) ∧
      d.mem (frame+24)=prior.length+xs.length ∧ d.input=s.input ∧ d.output=s.output ∧
      (∀j,128 ≤ j → j≠frame+24 → untouched a.arena a.bank (NativeErrataPublishAtCursor.destination a prior) xs.length j →
        outside a.arena a.origin a.side a.domain j → d.mem j=s.mem j)) ∧ program.room
end DynApproxIdx.Main.NativeErrataPublishSuffix


