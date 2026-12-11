-- Prove2me | Definitions.hex_bf.hex_c6.Def_DynApproxIdx_Main_NativeErrataTailSpan
-- name    : DynApproxIdx_Main_NativeErrataTailSpan
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T20:42:26.912608+00:00
-- url     : https://prove2.me/theorems/bfc6789f-07f0-552e-8e2c-ed1862d68b81
-- title:
--   Build filtered tails for a physical symbol handle
-- statement:
--   Reads the actual rank span, drops the first symbol, skips exhausted source rows and keeps one-letter owners with empty tails.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_5b.hex_eb.Def_DynApproxIdx_Main_NativeErrataSuffixSpan
import Definitions.hex_e2.hex_8d.Def_DynApproxIdx_Main_NativeErrataTailGroup

namespace DynApproxIdx.Main.NativeErrataTailSpan
open RangeTree.RAM NativeNumericFormation
open NativeLexCatalogOrder (Key)
open NativePublishTerminalCatalog (Entry)
open NativeErrataPayloadInvoke (Header Ready)
open NativeErrataDivergenceEntries (rowAt vectorAt)
open NativeErrataTailFilter (recipe semanticRows)
open NativeErrataPackedGroup (contents Recorded)

def program (back : Bool) := Cmd.seq NativeErrataPayloadInvoke.program
  (.seq (.set 34 0) (NativeErrataTailGroup.program back))

structure Input (back : Bool) (R frame ordered tag : ℕ) (h : Header) (ref : Key) (db : List Entry)
    (I : NatState→Prop) (s : NatState) : Prop where
  frameFit : 128 ≤ frame ∧ frame+21 < R
  regs : s.mem 63=frame ∧ s.mem 8=ordered ∧ s.mem 9=db.length ∧ s.mem 11=tag
  sizes : ordered < R ∧ db.length < R ∧ tag < R
  values : ∀v∈h.words,v < R
  arguments : wordsAt s.mem (frame+12) h.words
  decode : ∀u,Ready frame ordered db.length tag h u → (∀j,128 ≤ j → u.mem j=s.mem j) →
    NativeErrataTailGroup.Input back R ordered h.parent (rowAt h.rows h.written) (h.links+h.written)
      (vectorAt h.vectors h.stride h.written) h.stride h.scratch ref db I (u.put 34 0)

def Spec : Prop :=
  (∀ (back : Bool) (R frame ordered tag : ℕ) (h : Header) (ref : Key) (db : List Entry) (I : NatState→Prop) (s : NatState),
    Input back R frame ordered tag h ref db I s →
    let rows:=rowAt h.rows h.written
    let links:=h.links+h.written
    let vectors:=vectorAt h.vectors h.stride h.written
    let out:=contents (recipe back) db
    ∃ (cost : ℕ) (d : NatState),cost ≤ (3*(18*h.stride+64)+12)*db.length+19 ∧ BEval R (program back) s cost d ∧
      d.mem 50=out.length ∧ d.mem 63=frame ∧ wordsAt d.mem links ((List.range out.length).map (rowAt rows)) ∧
      (∀ (i : ℕ) (x : Entry) (f : NativeErrataPayload.Form),out[i]?=some (x,f) →
        Recorded back ref (recipe back) rows links vectors h.stride i x f d) ∧
      semanticRows back ref db = BatchedErrata.transform BatchedErrata.tails (db.map fun x=>(x.owner,x.key.text back)) ∧
      I d ∧ d.input=s.input ∧ d.output=s.output ∧
      (∀j,128 ≤ j → NativeErrataTransformDepthBucket.Apart j rows links vectors h.stride h.scratch db.length → d.mem j=s.mem j)) ∧
  ∀back,(program back).room
end DynApproxIdx.Main.NativeErrataTailSpan


