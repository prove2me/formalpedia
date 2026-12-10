-- Prove2me | Definitions.hex_34.hex_ae.Def_DynApproxIdx_Main_NativeErrataSuffixGroup
-- name    : DynApproxIdx_Main_NativeErrataSuffixGroup
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T18:27:29.198947+00:00
-- url     : https://prove2.me/theorems/34ae7ac5-fc43-5ee9-b458-ce5734b15f1b
-- title:
--   Materialize the exact suffix or tail catalog of an ordered group
-- statement:
--   The native packed scan writes one transformed entry for every selected parent rank and preserves the corresponding owner for each.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_bf.hex_70.Def_DynApproxIdx_Main_NativeErrataSuffixRows

namespace DynApproxIdx.Main.NativeErrataSuffixGroup
open RangeTree.RAM
open NativeLexCatalogOrder (Key)
open NativePublishTerminalCatalog (Entry)
open NativeErrataPayload (tasks pieces)
open NativeErrataBucketCopies (Frame Layout ReadyRow)
open NativeErrataSuffixRows (form recipe)
open NativeErrataDivergenceEntries (rowAt vectorAt prepared makeEntry)
open NativeCatalogSliceBatch (capacity)
open NativeNumericFormation (wordsAt)

def program (back dropHead : Bool) (atDepth : ℕ) := NativeErrataPackedGroup.program (recipe back dropHead atDepth)

structure Input (back dropHead : Bool) (R ordered parent rows links vectors stride table atDepth : ℕ) (ref : Key)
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
      NativeErrataDivergenceEntries.Layout R (rowAt rows w) (links+w) (vectorAt vectors stride w) stride v ∧
      6*capacity (tasks back ref x.key atDepth (pieces (form dropHead))) ≤ stride ∧
      NativeConstructErrataEntry.Input back R table (vectorAt vectors stride w) atDepth (rowAt rows w) (links+w)
        ref x (form dropHead) (prepared (rowAt rows w) (links+w) (vectorAt vectors stride w) stride 0 v)

def Spec : Prop :=
  (∀ (back dropHead : Bool) (R ordered parent rows links vectors stride table atDepth : ℕ) (ref : Key)
    (db : List Entry) (I : NatState→Prop) (s : NatState),
    Input back dropHead R ordered parent rows links vectors stride table atDepth ref db I s →
    ∃ (cost : ℕ) (d : NatState),cost ≤ (3*(18*stride+64)+12)*db.length+3 ∧
      BEval R (program back dropHead atDepth) s cost d ∧
      d.mem 50=db.length ∧ wordsAt d.mem links ((List.range db.length).map (rowAt rows)) ∧
      (∀i x,db[i]?=some x →
        let y:=makeEntry back ref x atDepth rows vectors stride i (form dropHead)
        wordsAt d.mem y.key.descriptor (y.descriptor back) ∧
        wordsAt d.mem y.key.vector (NativeCatalogSliceWindow.data y.key.slices) ∧
        y.key.text back=(x.key.text back).drop (atDepth+(if dropHead then 1 else 0)) ∧ y.owner=x.owner) ∧
      I d ∧ d.input=s.input ∧ d.output=s.output ∧ Frame rows links vectors stride table (3*db.length) 0 s d) ∧
  ∀back dropHead atDepth,(program back dropHead atDepth).room
end DynApproxIdx.Main.NativeErrataSuffixGroup


