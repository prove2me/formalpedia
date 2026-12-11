-- Prove2me | Definitions.hex_f1.hex_b4.Def_DynApproxIdx_Main_NativeErrataPublishAtCursor
-- name    : DynApproxIdx_Main_NativeErrataPublishAtCursor
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T20:42:20.394196+00:00
-- url     : https://prove2.me/theorems/f1b42f42-4ce5-5781-8f8f-253c90e92534
-- title:
--   Publish an errata catalog at the physical global cursor
-- statement:
--   The RAM reads the current global row count and derives the destination of the next search-row block.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_eb.hex_d4.Def_DynApproxIdx_Main_NativePublishErrataCatalogOffset
import Definitions.hex_17.hex_b8.Def_DynApproxIdx_Main_NativeSortAndInstallTerminal

namespace DynApproxIdx.Main.NativeErrataPublishAtCursor
open RangeTree.RAM
open RangeTree.RAM.Expr (reg)
open NativeNumericFormation (wordsAt)
open NativePublishTerminalCatalog (Entry untouched)
open NativeSortAndInstallTerminal (Parameters)
open NativeCatalogLookup (rowsAt)
open AnchorTerminalPostings (prefixLists outside)
open IndexedErrata (positions)

def args : List ℕ := [59,37,49,36,40]
def header (a : Parameters) := [a.arena,a.bank,a.origin,a.side,a.destination]
def destination (a : Parameters) (prior : List ErrataBuckets.Entry) := a.destination+2*prior.length
def target := reg 40+2*(.load (NativeErrataCallFrame.address 24))
def prepare := Cmd.seq (NativeErrataCallFrame.restore 25 args) (.set 40 target)
def program := Cmd.seq prepare NativePublishErrataCatalogOffset.program

def Decoded (frame input count dest : ℕ) (a : Parameters) (u : NatState) : Prop :=
  u.mem 63=frame ∧ u.mem 38=input ∧ u.mem 39=count ∧
  u.mem 59=a.arena ∧ u.mem 37=a.bank ∧ u.mem 49=a.origin ∧ u.mem 36=a.side ∧ u.mem 40=dest

structure Input (back : Bool) (R frame input : ℕ) (a : Parameters)
    (prior : List ErrataBuckets.Entry) (xs : List Entry) (s : NatState) : Prop where
  frameBounds : 128 ≤ frame ∧ frame+30 < R
  values : ∀j∈header a,j < R
  argsAt : wordsAt s.mem (frame+25) (header a)
  cursor : s.mem (frame+24)=prior.length ∧ prior.length < R
  pointers : s.mem 63=frame ∧ s.mem 38=input ∧ s.mem 39=xs.length
  decode : ∀u,Decoded frame input xs.length (destination a prior) a u →
    (∀j,128 ≤ j → u.mem j=s.mem j) →
    NativePublishErrataCatalogOffset.Input back R frame a.arena a.bank a.origin a.side a.domain input (destination a prior) prior xs u

def Spec : Prop :=
  (∀ (back : Bool) (R frame input : ℕ) (a : Parameters) (prior : List ErrataBuckets.Entry) (xs : List Entry) (s : NatState),
    Input back R frame input a prior xs s →
    ∃ d,BEval R program s (14*xs.length+15) d ∧ d.mem 63=frame ∧ rowsAt (destination a prior) (xs.map Entry.row) d.mem ∧
      prefixLists a.arena a.origin a.side a.domain d (fun i=>positions i 0 (prior++NativeBuildTerminalCatalog.abstractEntries back xs)) ∧
      d.mem (frame+24)=prior.length+xs.length ∧ d.input=s.input ∧ d.output=s.output ∧
      ∀ j,128 ≤ j → j≠frame+24 → untouched a.arena a.bank (destination a prior) xs.length j →
        outside a.arena a.origin a.side a.domain j → d.mem j=s.mem j) ∧ program.room
end DynApproxIdx.Main.NativeErrataPublishAtCursor


