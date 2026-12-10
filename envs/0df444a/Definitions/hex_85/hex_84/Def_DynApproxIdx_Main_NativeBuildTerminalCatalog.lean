-- Prove2me | Definitions.hex_85.hex_84.Def_DynApproxIdx_Main_NativeBuildTerminalCatalog
-- name    : DynApproxIdx_Main_NativeBuildTerminalCatalog
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T17:41:44.46875+00:00
-- url     : https://prove2.me/theorems/8584e8a0-f378-5d61-b1dc-92f798602594
-- title:
--   Build searchable terminal rows and their physical posting lists
-- statement:
--   The RAM serializes the terminal search keys and uses their emitted owners to form the posting lists. Search row ranks and posting coordinates agree with the same catalog order.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Compact terminal errata catalog construction.

import Definitions.hex_52.hex_84.Def_DynApproxIdx_Main_NativePublishTerminalCatalog

namespace DynApproxIdx.Main.NativeBuildTerminalCatalog
open RangeTree.RAM NativePublishTerminalCatalog NativeCatalogLookup AnchorTerminalPostings IndexedErrata
open RangeTree.RAM.Expr (reg)

def abstractEntries (back : Bool) (xs : List NativePublishTerminalCatalog.Entry) : List ErrataBuckets.Entry := xs.map (fun x=>(x.owner,x.key.text back))
def setSide := Cmd.set 40 (reg 36)
def program := Cmd.seq NativePublishTerminalCatalog.program (.seq setSide ingest)

structure Ready (back : Bool) (σ b bank origin side domain input dest : ℕ) (xs : List NativePublishTerminalCatalog.Entry) (s : NatState) : Prop where
  project : NativePublishTerminalCatalog.Input back (cap σ) b bank input dest xs s
  domainFit : domain ≤ cap σ
  within : ∀e∈xs,e.owner < domain
  originFit : origin < cap σ
  sideFit : side < cap σ
  regOrigin : s.mem 49=origin
  regSide : s.mem 36=side
  empty : prefixLists b origin side domain s (fun _=>[])
  handles : ∀i,i < domain → handle origin i side < cap σ ∧ bank≠handle origin i side
  counts : ∀i,i < domain → NativePublishTerminalCatalog.untouched b bank dest xs.length (countCell b (handle origin i side))
  rows : ∀j,dest ≤ j → j < dest+2*xs.length → AnchorTerminalPostings.outside b origin side domain j

def Spec := (∀ (back : Bool) (σ b bank origin side domain input dest : ℕ) (xs : List NativePublishTerminalCatalog.Entry) (s : NatState),
    Ready back σ b bank origin side domain input dest xs s →
    ∃ d,BEval (cap σ) program s (14*xs.length+6) d ∧ rowsAt dest (xs.map NativePublishTerminalCatalog.Entry.row) d.mem ∧
      prefixLists b origin side domain d (fun i=>positions i 0 (abstractEntries back xs)) ∧ d.mem 42=xs.length ∧
      d.input=s.input ∧ d.output=s.output ∧ ∀j,j≠38 → j≠40 → j≠41 → j≠42 → j≠43 → j≠44 →
        NativePublishTerminalCatalog.untouched b bank dest xs.length j → AnchorTerminalPostings.outside b origin side domain j → d.mem j=s.mem j) ∧ program.room
end DynApproxIdx.Main.NativeBuildTerminalCatalog


