-- Prove2me | Definitions.hex_34.hex_30.Def_DynApproxIdx_Main_NativeErrataLoadTransformDepthBucket
-- name    : DynApproxIdx_Main_NativeErrataLoadTransformDepthBucket
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T20:40:40.705074+00:00
-- url     : https://prove2.me/theorems/34307463-2a25-5aba-a2aa-1a4b3b8a161a
-- title:
--   Read and transform a physically selected divergence bucket
-- statement:
--   The program uses the actual stored rank span and divergence tag, preserving it in the call frame before building and committing the packed corrected output.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_33.hex_2b.Def_DynApproxIdx_Main_NativeErrataTransformDepthBucket

namespace DynApproxIdx.Main.NativeErrataLoadTransformDepthBucket
open RangeTree.RAM
open NativeLexCatalogOrder (Key)
open NativePublishTerminalCatalog (Entry)
open NativeErrataPayloadInvoke (Header Ready)
open NativeErrataPayloadCommit (record)
open NativeErrataBucketCopies (contents labels Recorded)
open NativeErrataDivergenceEntries (rowAt vectorAt)
open NativeNumericFormation (wordsAt)

open WeightedGroups (Item mass)
open NativeErrataTransformDepthBucket (Apart)

def latch := NativeErrataCallFrame.save 22 [41,11]
def program (back : Bool) := Cmd.seq NativeErrataBucketInput.program
  (.seq latch (NativeErrataTransformDepthBucket.program back))

def Loaded (frame table i key start count : ℕ) (s u : NatState) : Prop :=
  u.mem 63=frame ∧ u.mem 8=start ∧ u.mem 9=count ∧ u.mem 11=key ∧
  wordsAt u.mem (frame+21) [table,i,key] ∧
  ∀ j,128 ≤ j → j≠frame+22 → j≠frame+23 → u.mem j=s.mem j

structure Input (back edit : Bool) (R frame table i inTable start bank : ℕ) (h : Header)
    (bs : List Item) (ids : List ℕ) (ref : Key) (db : List Entry) (I : NatState→Prop) (s : NatState) : Prop where
  frameFit : 128 ≤ frame ∧ frame+24 < R
  pointer : s.mem 63=frame
  tableAt : s.mem (frame+21)=table
  range : NativeErrataBucketInput.Input R inTable start bank i bs ids s
  count : db.length=bs[i]!.2
  decode : ∀u,Loaded frame table i bs[i]!.1 (bank+mass (bs.take i)) db.length s u →
    NativeErrataTransformDepthBucket.Input back edit R frame (bank+mass (bs.take i)) bs[i]!.1 table i h ref db I u

def Spec : Prop :=
  (∀ (back edit : Bool) (R frame table i inTable start bank : ℕ) (h : Header)
    (bs : List Item) (ids : List ℕ) (ref : Key) (db : List Entry)
    (I : NatState→Prop) (s : NatState),Input back edit R frame table i inTable start bank h bs ids ref db I s →
    let rows:=rowAt h.rows h.written
    let links:=h.links+h.written
    let vectors:=vectorAt h.vectors h.stride h.written
    let out:=contents back edit ref db
    ∃ (cost : ℕ) (d : NatState),cost ≤ (3*(18*h.stride+64)+12)*db.length+32 ∧ BEval R (program back) s cost d ∧
      out.length ≤ 3*db.length ∧ d.mem (frame+20)=h.written+out.length ∧ d.mem 63=frame ∧
      wordsAt d.mem (record table i) [bs[i]!.1,links,out.length] ∧
      wordsAt d.mem links ((List.range out.length).map (rowAt rows)) ∧
      (∀ (j : ℕ) (x : Entry) (f : NativeErrataPayload.Form),out[j]?=some (x,f) → Recorded back ref rows links vectors h.stride j x f d) ∧
      out.map (fun p=>labels back ref p.1 p.2) =
        BatchedErrata.transform (if edit then ErrataDivergence.copies (ref.text back)
          else SubstitutionErrata.corrected (ref.text back)) (db.map fun x=>(x.owner,x.key.text back)) ∧
      d.input=s.input ∧ d.output=s.output ∧
      ∀ j,128 ≤ j → j≠frame+20 → j≠frame+22 → j≠frame+23 → (j < record table i ∨ record table i+3 ≤ j) →
        Apart j rows links vectors h.stride h.scratch db.length → d.mem j=s.mem j) ∧
  ∀back,(program back).room
end DynApproxIdx.Main.NativeErrataLoadTransformDepthBucket


