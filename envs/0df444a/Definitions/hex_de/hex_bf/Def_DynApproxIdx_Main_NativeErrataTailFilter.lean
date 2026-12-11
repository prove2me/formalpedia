-- Prove2me | Definitions.hex_de.hex_bf.Def_DynApproxIdx_Main_NativeErrataTailFilter
-- name    : DynApproxIdx_Main_NativeErrataTailFilter
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T20:32:41.209611+00:00
-- url     : https://prove2.me/theorems/debfbf6e-899d-52a2-9ff4-d2588dfc18b1
-- title:
--   Filter exhausted words while materializing a symbol tail
-- statement:
--   Reads the actual key length, emits a physically compact tail for nonempty words, and emits no row for exhausted words.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_bf.hex_70.Def_DynApproxIdx_Main_NativeErrataSuffixRows
import Definitions.hex_e3.hex_ff.Def_DynApproxIdx_Main_BatchedErrataSearch

namespace DynApproxIdx.Main.NativeErrataTailFilter
open RangeTree.RAM
open NativeLexCatalogOrder (Key)
open NativePublishTerminalCatalog (Entry)
open NativeErrataPayload (tasks pieces)
open NativeErrataDivergenceEntries (Layout prepared)
open NativeErrataPackedGroup (Recipe Step contents)
open NativeCatalogSliceBatch (capacity)
open NativeCatalogSliceWindow (spell)

def program (back : Bool) := Cmd.ifLt 0 (NativeCatalogSliceTask.member 33 2)
  (NativeErrataDivergenceEntries.emit back 0 [.tail]) (NativeErrataDivergenceEntries.emit back 0 [])

def recipe (back : Bool) : Recipe :=
  ⟨program back,fun _=>0,fun x=>if (x.key.text back).isEmpty then [] else [.tail]⟩

structure Input (back : Bool) (R table rows links vectors stride : ℕ) (ref : Key) (x : Entry) (s : NatState) : Prop where
  layout : Layout R rows links vectors stride s
  pointer : s.mem 33=x.key.descriptor
  address : 128 ≤ x.key.descriptor ∧ x.key.descriptor+2 < R
  lengthFit : (x.key.text back).length < R
  lengthAt : s.mem (x.key.descriptor+2)=(x.key.text back).length
  construct : (x.key.text back)≠[] →
    6*capacity (tasks back ref x.key 0 (pieces .tail)) ≤ stride ∧
    NativeConstructErrataEntry.Input back R table vectors 0 rows links ref x .tail (prepared rows links vectors stride 0 s)

def semanticRows (back : Bool) (ref : Key) (db : List Entry) :=
  (contents (recipe back) db).map fun (x,f)=>
    (x.owner,spell back (NativeErrataPayload.material back ref x.key 0 f))

def Spec : Prop :=
  (∀ (back : Bool) (R table rows links vectors stride : ℕ) (ref : Key) (x : Entry) (s : NatState),
    Input back R table rows links vectors stride ref x s →
    Step back R table rows links vectors stride ref (recipe back) x s) ∧
  (∀ (back : Bool) (ref : Key) (db : List Entry),
    (∀ x∈db,NativeErrataSliceCopies.valid back x.key.slices) →
    semanticRows back ref db = BatchedErrata.transform BatchedErrata.tails
      (db.map fun x=>(x.owner,x.key.text back))) ∧
  ∀back,(program back).room
end DynApproxIdx.Main.NativeErrataTailFilter


