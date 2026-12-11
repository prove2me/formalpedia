-- Prove2me | Definitions.hex_e2.hex_8d.Def_DynApproxIdx_Main_NativeErrataTailGroup
-- name    : DynApproxIdx_Main_NativeErrataTailGroup
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T20:34:09.124079+00:00
-- url     : https://prove2.me/theorems/e28dcd4f-de8f-5f29-8fd7-eb08f20b7a77
-- title:
--   Build an entire packed symbol-tail group
-- statement:
--   Streams exact nonempty-source tails over indirect physical rank references, preserves owners, and writes the compact output reference bank.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_de.hex_bf.Def_DynApproxIdx_Main_NativeErrataTailFilter

namespace DynApproxIdx.Main.NativeErrataTailGroup
open RangeTree.RAM
open NativeLexCatalogOrder (Key)
open NativePublishTerminalCatalog (Entry)
open NativeErrataBucketCopies (Frame Layout ReadyRow)
open NativeErrataTailFilter (recipe semanticRows)
open NativeErrataDivergenceEntries (rowAt vectorAt)
open NativeErrataPackedGroup (contents Recorded)
open NativeNumericFormation (wordsAt)

def program (back : Bool) := NativeErrataPackedGroup.program (recipe back)

structure Input (back : Bool) (R ordered parent rows links vectors stride table : ℕ) (ref : Key)
    (db : List Entry) (I : NatState→Prop) (s : NatState) : Prop where
  layout : Layout R rows links vectors stride table db.length
  valid : I s
  stable : ∀u d,I u → Frame rows links vectors stride table (3*db.length) 0 u d → I d
  size : ∀u,I u → u.mem 39=db.length
  endpoints : ∀ x∈db,NativeErrataSliceCopies.valid back x.key.slices
  decode : ∀u,I u → ∀ i w x,db[i]?=some x → w+3*(db.length-i) ≤ 3*db.length →
    u.mem 49=i → u.mem 50=w → ∃ id,
    NativeErrataPayloadRowInput.Input R ordered parent i id w rows links vectors stride x u ∧
    ∀v,ReadyRow w rows links vectors stride x u v →
      NativeErrataTailFilter.Input back R table (rowAt rows w) (links+w) (vectorAt vectors stride w) stride ref x v

def Spec : Prop :=
  (∀ (back : Bool) (R ordered parent rows links vectors stride table : ℕ) (ref : Key)
    (db : List Entry) (I : NatState→Prop) (s : NatState),
    Input back R ordered parent rows links vectors stride table ref db I s →
    let out:=contents (recipe back) db
    ∃ (cost : ℕ) (d : NatState),cost ≤ (3*(18*stride+64)+12)*db.length+3 ∧
      BEval R (program back) s cost d ∧
      d.mem 50=out.length ∧ wordsAt d.mem links ((List.range out.length).map (rowAt rows)) ∧
      (∀i x f,out[i]?=some (x,f) → Recorded back ref (recipe back) rows links vectors stride i x f d) ∧
      semanticRows back ref db = BatchedErrata.transform BatchedErrata.tails
        (db.map fun x=>(x.owner,x.key.text back)) ∧
      I d ∧ d.input=s.input ∧ d.output=s.output ∧ Frame rows links vectors stride table (3*db.length) 0 s d) ∧
  ∀back,(program back).room
end DynApproxIdx.Main.NativeErrataTailGroup


