-- Prove2me | Definitions.hex_f4.hex_9a.Def_DynApproxIdx_Main_NativeErrataTailOutputSpan
-- name    : DynApproxIdx_Main_NativeErrataTailOutputSpan
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T20:44:02.370173+00:00
-- url     : https://prove2.me/theorems/f49a6f1a-1688-5ab8-b128-b494b1e1a82a
-- title:
--   Build and publish a physical span of filtered errata tails
-- statement:
--   The tail constructor omits exhausted rows and publishes the actual count and base of the packed child reference table.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_bf.hex_c6.Def_DynApproxIdx_Main_NativeErrataTailSpan

namespace DynApproxIdx.Main.NativeErrataTailOutputSpan
open RangeTree.RAM NativeNumericFormation
open RangeTree.RAM.Expr (reg)
open NativeLexCatalogOrder (Key)
open NativePublishTerminalCatalog (Entry)
open NativeErrataPayloadInvoke (Header)
open NativeErrataDivergenceEntries (rowAt vectorAt)
open NativeErrataTailFilter (recipe semanticRows)
open NativeErrataPackedGroup (contents Recorded)

def publish := cmds [.set 8 (reg 52),.set 9 (reg 50)]
def program (back : Bool) := Cmd.seq (NativeErrataTailSpan.program back) publish

def Spec : Prop :=
  (∀ (back : Bool) (R frame ordered tag : ℕ) (h : Header) (ref : Key) (db : List Entry) (I : NatState→Prop) (s : NatState),
    NativeErrataTailSpan.Input back R frame ordered tag h ref db I s →
    let rows:=rowAt h.rows h.written
    let links:=h.links+h.written
    let vectors:=vectorAt h.vectors h.stride h.written
    let out:=contents (recipe back) db
    ∃ (cost : ℕ) (d : NatState),cost ≤ (3*(18*h.stride+64)+12)*db.length+21 ∧ BEval R (program back) s cost d ∧
      d.mem 8=links ∧ d.mem 9=out.length ∧ d.mem 63=frame ∧ wordsAt d.mem links ((List.range out.length).map (rowAt rows)) ∧
      (∀ (i : ℕ) (x : Entry) (f : NativeErrataPayload.Form),out[i]?=some (x,f) →
        Recorded back ref (recipe back) rows links vectors h.stride i x f d) ∧
      semanticRows back ref db = BatchedErrata.transform BatchedErrata.tails (db.map fun x=>(x.owner,x.key.text back)) ∧
      d.input=s.input ∧ d.output=s.output ∧
      (∀j,128 ≤ j → NativeErrataTransformDepthBucket.Apart j rows links vectors h.stride h.scratch db.length → d.mem j=s.mem j)) ∧
  ∀back,(program back).room
end DynApproxIdx.Main.NativeErrataTailOutputSpan


