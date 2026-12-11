-- Prove2me | Definitions.hex_f1.hex_73.Def_DynApproxIdx_Main_NativeErrataBucketPassStep
-- name    : DynApproxIdx_Main_NativeErrataBucketPassStep
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T20:42:09.253619+00:00
-- url     : https://prove2.me/theorems/f1737f2b-bf3d-543f-8e58-f5c645ce8a3d
-- title:
--   Advance the native bucket transformation pass by one source bucket
-- statement:
--   Preserves the original weighted routing arguments across the transform, commits the corrected rank record, and advances the physical bucket cursor.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_34.hex_30.Def_DynApproxIdx_Main_NativeErrataLoadTransformDepthBucket

namespace DynApproxIdx.Main.NativeErrataBucketPassStep
open RangeTree.RAM
open NativeLexCatalogOrder (Key)
open NativePublishTerminalCatalog (Entry)
open NativeErrataPayloadInvoke (Header)
open NativeErrataLoadTransformDepthBucket (Loaded)
open NativeErrataTransformDepthBucket (Apart)
open NativeErrataPayloadCommit (record)
open NativeErrataBucketCopies (contents labels Recorded)
open NativeErrataDivergenceEntries (rowAt vectorAt)
open NativeNumericFormation (wordsAt)
open WeightedGroups (Item)

def cursorRegisters : List ℕ := [40,41,42,43,44]
def save := NativeErrataCallFrame.save 0 cursorRegisters
def restore := NativeErrataCallFrame.restore 0 cursorRegisters

def program (back : Bool) := Cmd.seq save
  (.seq (NativeErrataLoadTransformDepthBucket.program back) (.seq restore (incr 41)))

def Cursor (frame inTable i start bank total : ℕ) (s : NatState) : Prop :=
  s.mem 63=frame ∧ s.mem 40=inTable ∧ s.mem 41=i ∧ s.mem 42=start ∧ s.mem 43=bank ∧ s.mem 44=total

def Outside (frame recordAt : ℕ) (h : Header) (n j : ℕ) :=
  (j < frame ∨ frame+5 ≤ j) ∧ j≠frame+20 ∧ j≠frame+22 ∧ j≠frame+23 ∧
  (j < recordAt ∨ recordAt+3 ≤ j) ∧
  Apart j (rowAt h.rows h.written) (h.links+h.written) (vectorAt h.vectors h.stride h.written) h.stride h.scratch n

structure Input (back edit : Bool) (R frame table i inTable start bank : ℕ) (h : Header)
    (bs : List Item) (ids : List ℕ) (ref : Key) (db : List Entry) (I : NatState→Prop) (s : NatState) : Prop where
  cursor : Cursor frame inTable i start bank bs.length s
  room : 128 ≤ frame ∧ frame+24 < R
  controlFit : inTable < R ∧ i < bs.length ∧ start < R ∧ bank < R ∧ bs.length < R
  frameSeparate : frame+24 ≤ h.rows ∧ frame+24 ≤ h.links ∧ frame+24 ≤ h.vectors ∧ frame+24 ≤ h.scratch
  recordLow : 128 ≤ record table i
  outputRecord : record table i+3 ≤ frame ∨ frame+24 ≤ record table i
  decode : ∀u,Cursor frame inTable i start bank bs.length u →
    (∀j,128 ≤ j → (j < frame ∨ frame+5 ≤ j) → u.mem j=s.mem j) →
    NativeErrataLoadTransformDepthBucket.Input back edit R frame table i inTable start bank h bs ids ref db I u

def Spec : Prop :=
  (∀ (back edit : Bool) (R frame table i inTable start bank : ℕ) (h : Header)
    (bs : List Item) (ids : List ℕ) (ref : Key) (db : List Entry) (I : NatState→Prop) (s : NatState),
    Input back edit R frame table i inTable start bank h bs ids ref db I s →
    let rows:=rowAt h.rows h.written
    let links:=h.links+h.written
    let vectors:=vectorAt h.vectors h.stride h.written
    let out:=contents back edit ref db
    ∃ (cost : ℕ) (d : NatState),cost ≤ (3*(18*h.stride+64)+12)*db.length+43 ∧ BEval R (program back) s cost d ∧
      out.length ≤ 3*db.length ∧ d.mem (frame+20)=h.written+out.length ∧
      Cursor frame inTable (i+1) start bank bs.length d ∧ wordsAt d.mem (record table i) [bs[i]!.1,links,out.length] ∧
      wordsAt d.mem links ((List.range out.length).map (rowAt rows)) ∧
      (∀ (j : ℕ) (x : Entry) (f : NativeErrataPayload.Form),out[j]?=some (x,f) → Recorded back ref rows links vectors h.stride j x f d) ∧
      out.map (fun p=>labels back ref p.1 p.2) =
        BatchedErrata.transform (if edit then ErrataDivergence.copies (ref.text back)
          else SubstitutionErrata.corrected (ref.text back)) (db.map fun x=>(x.owner,x.key.text back)) ∧
      d.input=s.input ∧ d.output=s.output ∧ ∀ j,128 ≤ j → Outside frame (record table i) h db.length j → d.mem j=s.mem j) ∧
  ∀back,(program back).room
end DynApproxIdx.Main.NativeErrataBucketPassStep


