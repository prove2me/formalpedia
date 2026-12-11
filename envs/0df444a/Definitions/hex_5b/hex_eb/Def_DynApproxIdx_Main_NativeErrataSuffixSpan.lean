-- Prove2me | Definitions.hex_5b.hex_eb.Def_DynApproxIdx_Main_NativeErrataSuffixSpan
-- name    : DynApproxIdx_Main_NativeErrataSuffixSpan
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T20:41:05.322141+00:00
-- url     : https://prove2.me/theorems/5bebd2ff-e8b4-555c-a81c-35da24e3d5f5
-- title:
--   Build all suffix rows from the physical weighted source handle
-- statement:
--   Reads the actual rank range and depth and emits compact clipped suffix descriptors with their original owners.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_e5.hex_79.Def_DynApproxIdx_Main_NativeErrataPayloadInvoke
import Definitions.hex_34.hex_ae.Def_DynApproxIdx_Main_NativeErrataSuffixGroup
import Definitions.hex_33.hex_2b.Def_DynApproxIdx_Main_NativeErrataTransformDepthBucket

namespace DynApproxIdx.Main.NativeErrataSuffixSpan
open RangeTree.RAM NativeNumericFormation
open NativeLexCatalogOrder (Key)
open NativePublishTerminalCatalog (Entry)
open NativeErrataPayloadInvoke (Header Ready)
open NativeErrataDivergenceEntries (rowAt vectorAt makeEntry)

def program (back : Bool) := Cmd.seq NativeErrataPayloadInvoke.program (NativeErrataSuffixGroup.program back false 0)

structure Input (back : Bool) (R frame ordered depth : ℕ) (h : Header) (ref : Key) (db : List Entry)
    (I : NatState→Prop) (s : NatState) : Prop where
  frameFit : 128 ≤ frame ∧ frame+21 < R
  regs : s.mem 63=frame ∧ s.mem 8=ordered ∧ s.mem 9=db.length ∧ s.mem 11=depth
  sizes : ordered < R ∧ db.length < R ∧ depth < R
  values : ∀v∈h.words,v < R
  arguments : wordsAt s.mem (frame+12) h.words
  decode : ∀u,Ready frame ordered db.length depth h u → (∀j,128 ≤ j → u.mem j=s.mem j) →
    NativeErrataSuffixGroup.Input back false R ordered h.parent (rowAt h.rows h.written) (h.links+h.written)
      (vectorAt h.vectors h.stride h.written) h.stride h.scratch depth ref db I u

def Spec : Prop :=
  (∀ (back : Bool) (R frame ordered depth : ℕ) (h : Header) (ref : Key) (db : List Entry) (I : NatState→Prop) (s : NatState),
    Input back R frame ordered depth h ref db I s →
    let rows:=rowAt h.rows h.written
    let links:=h.links+h.written
    let vectors:=vectorAt h.vectors h.stride h.written
    ∃ (cost : ℕ) (d : NatState),cost ≤ (3*(18*h.stride+64)+12)*db.length+18 ∧ BEval R (program back) s cost d ∧
      d.mem 50=db.length ∧ d.mem 63=frame ∧ wordsAt d.mem links ((List.range db.length).map (rowAt rows)) ∧
      (∀ (i : ℕ) (x : Entry),db[i]?=some x → let y:=makeEntry back ref x depth rows vectors h.stride i .suffix
        wordsAt d.mem y.key.descriptor (y.descriptor back) ∧
        wordsAt d.mem y.key.vector (NativeCatalogSliceWindow.data y.key.slices) ∧
        y.key.text back=(x.key.text back).drop depth ∧ y.owner=x.owner) ∧
      I d ∧ d.input=s.input ∧ d.output=s.output ∧
      (∀j,128 ≤ j → NativeErrataTransformDepthBucket.Apart j rows links vectors h.stride h.scratch db.length → d.mem j=s.mem j)) ∧
  ∀back,(program back).room
end DynApproxIdx.Main.NativeErrataSuffixSpan


