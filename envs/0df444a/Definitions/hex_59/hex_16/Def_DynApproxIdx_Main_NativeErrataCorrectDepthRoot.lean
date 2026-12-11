-- Prove2me | Definitions.hex_59.hex_16.Def_DynApproxIdx_Main_NativeErrataCorrectDepthRoot
-- name    : DynApproxIdx_Main_NativeErrataCorrectDepthRoot
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T20:46:31.105944+00:00
-- url     : https://prove2.me/theorems/5916a1c3-63f1-589d-a227-32379724cb4a
-- title:
--   Materialize the routed majority reference and build all corrected depth payloads
-- statement:
--   Reads the retained reference and root job fields from the actual packed depth routing, then writes one physical corrected table and descriptor bank.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_c7.hex_92.Def_DynApproxIdx_Main_NativeRetainedMajorityRow
import Definitions.hex_cc.hex_a4.Def_DynApproxIdx_Main_NativeErrataDepthPassSetup
import Definitions.hex_cc.hex_1a.Def_DynApproxIdx_Main_NativeErrataPackedCorrectedBank

namespace DynApproxIdx.Main.NativeErrataCorrectDepthRoot
open RangeTree.RAM NativeNumericFormation
open NativeLexCatalogOrder (Key)
open NativePublishTerminalCatalog (Entry)
open NativeErrataPayloadInvoke (Header)
open NativePackedSymbolRouting (arenaEnd buckets projection queue nodes)
open NativeErrataRoutingBuild (Job)
open WeightedGroups (Item mass)

def material (back : Bool) (row dst keep : ℕ) (key : Key) : Entry :=
  ⟨⟨row,dst,NativeCatalogSliceWindow.window back key.slices 0 keep⟩,0⟩

def prep := Cmd.seq (NativeErrataCallFrame.restore 32 [6]) (NativeErrataCallFrame.restore 35 [10,14,16])
def program (back : Bool) := Cmd.seq prep (.seq (NativeRetainedMajorityRow.program back)
  (.seq NativeErrataDepthPassSetup.program (NativeErrataBucketPass.program back)))

def Preserved (link row dst : ℕ) (key : Key) (u v : NatState) : Prop :=
  ∀ j,128 ≤ j → j≠link → (j < row ∨ row+4 ≤ j) → (j < dst ∨ dst+6*key.slices.length ≤ j) → v.mem j=u.mem j

structure Input (back edit : Bool) (R frame g n bank source id keep dst row link correctedTable : ℕ)
    (bs : List Item) (trace : List Job) (ids : List ℕ) (key : Key) (h : Header)
    (dbs : List (List Entry)) (V : NatState→Prop) (s : NatState) : Prop where
  frameBounds : 128 ≤ frame ∧ frame+38 < R
  floor : 128 ≤ g
  arena : arenaEnd g n < R
  bankFit : bank < R
  size : bs.length < R
  ptr : s.mem 63=frame
  header : s.mem (frame+32)=g ∧ wordsAt s.mem (frame+35) [dst,row,link]
  destinations : dst < R ∧ row < R ∧ link < R
  decode : ∀u,u.mem 63=frame → u.mem 6=g → u.mem 10=dst → u.mem 14=row → u.mem 16=link →
    (∀j,128 ≤ j → u.mem j=s.mem j) → NativeRetainedMajorityRow.Input back R g source id keep dst row link key u
  readPass : ∀u,u.mem 63=frame → Preserved link row dst key s u →
    u.mem (frame+32)=g ∧ u.mem (frame+34)=n ∧ u.mem (g+13)=bank ∧
    NativeErrataRoutingLog.Visits (projection g n) bs
      [(NativeErrataRoutingBuild.rootTask bs (nodes g n),NativeErrataRoutingBuild.target bs)] trace ∧
    wordsAt u.mem (queue g n) (NativeErrataRoutingBuild.data trace)
  correct : ∀u,NativeErrataBucketPassStep.Cursor frame (buckets g n) 0 (projection g n) bank bs.length u →
    u.mem 6=g → Preserved link row dst key s u →
    wordsAt u.mem row ((material back row dst keep key).descriptor back) → u.mem link=row →
    wordsAt u.mem dst (NativeCatalogSliceWindow.data (material back row dst keep key).key.slices) →
    NativeErrataBucketPass.Input back edit R frame correctedTable (buckets g n) (projection g n) bank h
      bs ids (material back row dst keep key).key dbs V u

def Spec : Prop :=
  (∀ (back edit : Bool) (R frame g n bank source id keep dst row link correctedTable : ℕ)
    (bs : List Item) (trace : List Job) (ids : List ℕ) (key : Key) (h : Header)
    (dbs : List (List Entry)) (V : NatState→Prop) (s : NatState),
    Input back edit R frame g n bank source id keep dst row link correctedTable bs trace ids key h dbs V s →
    let ref:=(material back row dst keep key).key
    let corrected:=NativeErrataPackedCorrectedBank.items back edit ref bs dbs
    let total:=mass corrected
    ∃ (cost : ℕ) (d : NatState),cost ≤ 18*key.slices.length+32+(dbs.map (NativeErrataBucketPass.budget h)).sum ∧
      BEval R (program back) s cost d ∧ ref.text back=(key.text back).take keep ∧ (ref.text back).length=keep ∧
      NativeErrataBucketPass.Materialized back edit frame correctedTable h bs ref dbs bs.length d ∧ V d ∧
      corrected.map Prod.fst=bs.map Prod.fst ∧ wordsAt d.mem correctedTable (NativeErrataBuckets.records h.links corrected) ∧
      wordsAt d.mem h.links (NativeErrataPackedCorrectedBank.references h.rows total) ∧ d.mem (frame+20)=total ∧
      d.input=s.input ∧ d.output=s.output) ∧ ∀back,(program back).room
end DynApproxIdx.Main.NativeErrataCorrectDepthRoot


