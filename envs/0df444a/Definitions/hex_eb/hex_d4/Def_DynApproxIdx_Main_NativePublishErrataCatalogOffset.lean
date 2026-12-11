-- Prove2me | Definitions.hex_eb.hex_d4.Def_DynApproxIdx_Main_NativePublishErrataCatalogOffset
-- name    : DynApproxIdx_Main_NativePublishErrataCatalogOffset
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T20:35:59.833557+00:00
-- url     : https://prove2.me/theorems/ebd4d8af-b5f6-56b7-9fbd-7ba32056e714
-- title:
--   Publish one physical ordered catalog at the global dictionary offset
-- statement:
--   The constructor writes the search rows, appends the owner coordinates after the existing catalog prefix, and updates the actual global cursor.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_9f.hex_bf.Def_DynApproxIdx_Main_NativeAppendErrataPostings
import Definitions.hex_f6.hex_c8.Def_DynApproxIdx_Main_NativeErrataCallFrame
import Definitions.hex_85.hex_84.Def_DynApproxIdx_Main_NativeBuildTerminalCatalog

namespace DynApproxIdx.Main.NativePublishErrataCatalogOffset
open RangeTree.RAM NativeNumericFormation NativePublishTerminalCatalog
open AnchorTerminalPostings AnchorCartesianRows IndexedErrata NativeCatalogLookup RangeTableArenas
open RangeTree.RAM.Expr (reg)

def cursorAddress := NativeErrataCallFrame.address 24
def setup := cmds [.set 40 (reg 36),.set 45 (.load cursorAddress),.set 42 (reg 45),.set 39 (reg 45+reg 39)]
def advance := Cmd.store cursorAddress (reg 42)
def program := Cmd.seq NativePublishTerminalCatalog.program (.seq setup (.seq NativeAppendErrataPostings.program advance))

structure Input (back : Bool) (R frame base bank origin side domain input dest : ℕ)
    (prior : List ErrataBuckets.Entry) (xs : List NativePublishTerminalCatalog.Entry) (s : NatState) : Prop where
  project : NativePublishTerminalCatalog.Input back R base bank input dest xs s
  frameFit : 128 ≤ frame ∧ frame+24 < R
  frameReg : s.mem 63=frame
  offset : s.mem (frame+24)=prior.length
  cursorSafe : NativePublishTerminalCatalog.untouched base bank dest xs.length (frame+24) ∧
    AnchorTerminalPostings.outside base origin side domain (frame+24)
  total : prior.length+xs.length < R
  domainFit : domain ≤ R
  within : ∀e∈xs,e.owner < domain
  originFit : origin < R
  sideFit : side < R
  regOrigin : s.mem 49=origin
  regSide : s.mem 36=side
  priorAt : prefixLists base origin side domain s (fun i=>positions i 0 prior)
  handles : ∀i < domain,handle origin i side < R ∧ bank≠handle origin i side
  counts : ∀i < domain,NativePublishTerminalCatalog.untouched base bank dest xs.length (countCell base (handle origin i side))
  postings : ∀i < domain,∀j < (positions i 0 prior).length,
    NativePublishTerminalCatalog.untouched base bank dest xs.length (axis base (handle origin i side) j)
  rows : ∀j,dest ≤ j → j < dest+2*xs.length → AnchorTerminalPostings.outside base origin side domain j ∧ j≠frame+24

def Spec : Prop :=
  (∀ (back : Bool) (R frame base bank origin side domain input dest : ℕ)
    (prior : List ErrataBuckets.Entry) (xs : List NativePublishTerminalCatalog.Entry) (s : NatState),
    Input back R frame base bank origin side domain input dest prior xs s →
    ∃ d,BEval R program s (14*xs.length+9) d ∧ rowsAt dest (xs.map NativePublishTerminalCatalog.Entry.row) d.mem ∧
      prefixLists base origin side domain d (fun i=>positions i 0 (prior++NativeBuildTerminalCatalog.abstractEntries back xs)) ∧
      d.mem (frame+24)=prior.length+xs.length ∧ d.mem 63=frame ∧ d.input=s.input ∧ d.output=s.output ∧
      ∀ j,128 ≤ j → j≠frame+24 → NativePublishTerminalCatalog.untouched base bank dest xs.length j →
        AnchorTerminalPostings.outside base origin side domain j → d.mem j=s.mem j) ∧ program.room
end DynApproxIdx.Main.NativePublishErrataCatalogOffset


