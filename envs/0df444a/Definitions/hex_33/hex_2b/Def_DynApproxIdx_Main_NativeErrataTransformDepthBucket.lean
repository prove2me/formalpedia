-- Prove2me | Definitions.hex_33.hex_2b.Def_DynApproxIdx_Main_NativeErrataTransformDepthBucket
-- name    : DynApproxIdx_Main_NativeErrataTransformDepthBucket
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T20:39:03.097064+00:00
-- url     : https://prove2.me/theorems/332b54cd-441f-5ab9-be56-6a61156608ac
-- title:
--   Transform one compact depth bucket and publish its packed output
-- statement:
--   Materializes the exact edit or substitution copies with new physical descriptors and a compact reference bank. It commits the real output width, including zero.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_95.hex_28.Def_DynApproxIdx_Main_NativeErrataPayloadCommit

namespace DynApproxIdx.Main.NativeErrataTransformDepthBucket
open RangeTree.RAM
open NativeLexCatalogOrder (Key)
open NativePublishTerminalCatalog (Entry)
open NativeErrataPayloadInvoke (Header Ready)
open NativeErrataPayloadCommit (record)
open NativeErrataBucketCopies (contents labels Recorded)
open NativeErrataDivergenceEntries (rowAt vectorAt)
open NativeNumericFormation (wordsAt)

def program (back : Bool) := Cmd.seq NativeErrataPayloadInvoke.program
  (.seq (NativeErrataBucketCopies.program back) NativeErrataPayloadCommit.program)

def Apart (out : ℕ) (rows links vectors stride scratch n : ℕ) :=
  (out < rows ∨ rowAt rows (3*n) ≤ out) ∧ (out < links ∨ links+3*n ≤ out) ∧
  (out < vectors ∨ vectorAt vectors stride (3*n) ≤ out) ∧ (out < scratch ∨ scratch+12 ≤ out)

structure Input (back edit : Bool) (R frame ordered depth table i : ℕ) (h : Header) (ref : Key) (db : List Entry)
    (I : NatState→Prop) (s : NatState) : Prop where
  frameFit : 128 ≤ frame ∧ frame+24 < R
  reach : 128 ≤ table ∧ record table i+3 < R
  allocation : frame+24 ≤ h.rows ∧ frame+24 ≤ h.links ∧ frame+24 ≤ h.vectors ∧ frame+24 ≤ h.scratch
  tableApart : record table i+3 ≤ frame ∨ frame+24 ≤ record table i
  recordBelow : record table i+3 ≤ h.rows ∧ record table i+3 ≤ h.links ∧
    record table i+3 ≤ h.vectors ∧ record table i+3 ≤ h.scratch
  counts : ordered < R ∧ depth < R ∧ h.written+3*db.length < R
  linkFit : h.links+h.written < R
  values : ∀v∈h.words,v < R
  registers : s.mem 63=frame ∧ s.mem 8=ordered ∧ s.mem 9=db.length ∧ s.mem 11=depth
  memories : wordsAt s.mem (frame+12) h.words ∧ wordsAt s.mem (frame+21) [table,i,depth]
  refReady : NativeErrataSliceCopies.valid back ref.slices
  sourceReady : ∀ x∈db,NativeErrataSliceCopies.valid back x.key.slices
  decode : ∀u,Ready frame ordered db.length depth h u → (∀ j,128 ≤ j → u.mem j=s.mem j) →
    NativeErrataBucketCopies.Input back edit R ordered h.parent (rowAt h.rows h.written) (h.links+h.written)
      (vectorAt h.vectors h.stride h.written) h.stride h.scratch ref db I u

def Spec : Prop :=
  (∀ (back edit : Bool) (R frame ordered depth table i : ℕ) (h : Header) (ref : Key) (db : List Entry)
    (I : NatState→Prop) (s : NatState),Input back edit R frame ordered depth table i h ref db I s →
    let rows:=rowAt h.rows h.written
    let links:=h.links+h.written
    let vectors:=vectorAt h.vectors h.stride h.written
    let out:=contents back edit ref db
    ∃ (cost : ℕ) (d : NatState),cost ≤ (3*(18*h.stride+64)+12)*db.length+26 ∧ BEval R (program back) s cost d ∧
      out.length ≤ 3*db.length ∧ d.mem (frame+20)=h.written+out.length ∧ d.mem 63=frame ∧
      wordsAt d.mem (record table i) [depth,links,out.length] ∧
      wordsAt d.mem links ((List.range out.length).map (rowAt rows)) ∧
      (∀ (j : ℕ) (x : Entry) (f : NativeErrataPayload.Form),out[j]?=some (x,f) → Recorded back ref rows links vectors h.stride j x f d) ∧
      out.map (fun p=>labels back ref p.1 p.2) =
        BatchedErrata.transform (if edit then ErrataDivergence.copies (ref.text back)
          else SubstitutionErrata.corrected (ref.text back)) (db.map fun x=>(x.owner,x.key.text back)) ∧
      d.input=s.input ∧ d.output=s.output ∧
      ∀ j,128 ≤ j → j≠frame+20 → (j < record table i ∨ record table i+3 ≤ j) →
        Apart j rows links vectors h.stride h.scratch db.length → d.mem j=s.mem j) ∧
  ∀back,(program back).room
end DynApproxIdx.Main.NativeErrataTransformDepthBucket


