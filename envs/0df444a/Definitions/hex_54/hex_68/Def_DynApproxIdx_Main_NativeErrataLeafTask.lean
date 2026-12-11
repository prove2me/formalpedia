-- Prove2me | Definitions.hex_54.hex_68.Def_DynApproxIdx_Main_NativeErrataLeafTask
-- name    : DynApproxIdx_Main_NativeErrataLeafTask
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T20:37:38.198924+00:00
-- url     : https://prove2.me/theorems/546861f9-59dd-51ec-8066-a1ac2a0d2475
-- title:
--   Install a physical leaf task and retain the recursive stack cursor
-- statement:
--   The leaf branch uses the actual task reference table and count, appends the requested catalog to the global postings, and restores the pending stack position.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_eb.hex_d4.Def_DynApproxIdx_Main_NativePublishErrataCatalogOffset
import Definitions.hex_7b.hex_98.Def_DynApproxIdx_Main_NativeErrataTaskStackIO
import Definitions.hex_17.hex_b8.Def_DynApproxIdx_Main_NativeSortAndInstallTerminal

namespace DynApproxIdx.Main.NativeErrataLeafTask
open RangeTree.RAM NativeNumericFormation
open RangeTree.RAM.Expr (reg)
open NativePublishTerminalCatalog (Entry)
open NativeSortAndInstallTerminal (Parameters)
open AnchorTerminalPostings (prefixLists)
open IndexedErrata (positions)

def saved : List ℕ := [59,61]
def args : List ℕ := [59,37,49,36,40]
def header (a : Parameters) := [a.arena,a.bank,a.origin,a.side,a.destination]
def source := cmds [.set 38 (reg 51),.set 39 (reg 52)]
def program := Cmd.seq (NativeErrataCallFrame.save 30 saved)
  (.seq source (.seq (NativeErrataCallFrame.restore 25 args)
    (.seq NativePublishErrataCatalogOffset.program (NativeErrataCallFrame.restore 30 saved))))

def Decoded (frame input count : ℕ) (a : Parameters) (u : NatState) : Prop :=
  u.mem 63=frame ∧ u.mem 38=input ∧ u.mem 39=count ∧
  u.mem 59=a.arena ∧ u.mem 37=a.bank ∧ u.mem 49=a.origin ∧ u.mem 36=a.side ∧ u.mem 40=a.destination

structure Input (back : Bool) (R frame stack top input : ℕ) (a : Parameters)
    (prior : List ErrataBuckets.Entry) (xs : List Entry) (s : NatState) : Prop where
  frameFit : 128 ≤ frame ∧ frame+32 < R
  values : stack < R ∧ top < R ∧ input < R ∧ xs.length < R ∧ ∀ v∈header a,v < R
  argsAt : wordsAt s.mem (frame+25) (header a)
  stackAt : NativeErrataTaskStackIO.layout stack top frame s
  sourceAt : s.mem 51=input ∧ s.mem 52=xs.length
  keep : ∀j∈([frame+30,frame+31] : List ℕ),
    NativePublishTerminalCatalog.untouched a.arena a.bank a.destination xs.length j ∧
    AnchorTerminalPostings.outside a.arena a.origin a.side a.domain j
  make : ∀u,Decoded frame input xs.length a u →
    (∀j,128 ≤ j → (j < frame+30 ∨ frame+32 ≤ j) → u.mem j=s.mem j) →
    NativePublishErrataCatalogOffset.Input back R frame a.arena a.bank a.origin a.side a.domain input a.destination prior xs u

def Spec : Prop :=
  (∀ (back : Bool) (R frame stack top input : ℕ) (a : Parameters)
    (prior : List ErrataBuckets.Entry) (xs : List Entry) (s : NatState),Input back R frame stack top input a prior xs s →
    ∃ d,BEval R program s (14*xs.length+20) d ∧ NativeErrataTaskStackIO.layout stack top frame d ∧
      NativeCatalogLookup.rowsAt a.destination (xs.map Entry.row) d.mem ∧
      prefixLists a.arena a.origin a.side a.domain d (fun i=>positions i 0 (prior++NativeBuildTerminalCatalog.abstractEntries back xs)) ∧
      d.mem (frame+24)=prior.length+xs.length ∧ d.input=s.input ∧ d.output=s.output ∧
      ∀ j,128 ≤ j → j≠frame+24 → (j < frame+30 ∨ frame+32 ≤ j) →
        NativePublishTerminalCatalog.untouched a.arena a.bank a.destination xs.length j →
        AnchorTerminalPostings.outside a.arena a.origin a.side a.domain j → d.mem j=s.mem j) ∧ program.room
end DynApproxIdx.Main.NativeErrataLeafTask


