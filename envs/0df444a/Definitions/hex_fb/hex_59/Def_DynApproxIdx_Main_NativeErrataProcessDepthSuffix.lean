-- Prove2me | Definitions.hex_fb.hex_59.Def_DynApproxIdx_Main_NativeErrataProcessDepthSuffix
-- name    : DynApproxIdx_Main_NativeErrataProcessDepthSuffix
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T22:49:22.626737+00:00
-- url     : https://prove2.me/theorems/fb59fcfe-db24-5ba9-a96f-c44cd0106393
-- title:
--   Publish a depth suffix catalog and stage its symbol descendants
-- statement:
--   The native program allocates and routes the physical suffix rows, publishes their exact owner and word entries, and runs all symbol-handle child passes.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_6e.hex_8e.Def_DynApproxIdx_Main_NativeErrataAllocateDepthSuffix
import Definitions.hex_82.hex_3a.Def_DynApproxIdx_Main_NativeErrataPublishSuffix
import Definitions.hex_4b.hex_bf.Def_DynApproxIdx_Main_NativeErrataSymbolHandlePass

namespace DynApproxIdx.Main.NativeErrataProcessDepthSuffix
open RangeTree.RAM
open NativeLexCatalogOrder (Key)
open NativePublishTerminalCatalog (Entry)
open NativeErrataPayloadInvoke (Header)
open NativeErrataAllocatePayload (Allocated)
open NativeErrataAllocateDepthSuffix (Layout Image)
open NativeSortAndInstallTerminal (Parameters)
open NativeCatalogLookup (rowsAt)
open AnchorTerminalPostings (prefixLists)
open IndexedErrata (positions)
open WeightedGroups (Item)
open GroupRouting (Piece)

structure Stages where
  preorder : ℕ
  raw : ℕ
  lower : ℕ
  same : ℕ

def program (back edit : Bool) (x : Layout) (stage : Stages) :=
  Cmd.seq (NativeErrataAllocateDepthSuffix.program back x)
    (.seq NativeErrataPublishSuffix.program (NativeErrataSymbolHandlePass.program back edit stage.raw stage.lower stage.same))

def entries (back : Bool) (x : Layout) (h : Header) (majority : Key) (depth : ℕ) (db : List Entry) :=
  (List.range db.length).map fun i=>NativeErrataDepthSuffixSymbols.entry back majority
    (NativeErrataPhysicalBucketContents.pick db i) depth (Allocated h x.start db.length) i

def Posted (back : Bool) (frame : ℕ) (a : Parameters) (prior : List ErrataBuckets.Entry) (xs : List Entry) (v : NatState) : Prop :=
  v.mem 63=frame ∧ rowsAt (NativeErrataPublishAtCursor.destination a prior) (xs.map Entry.row) v.mem ∧
  prefixLists a.arena a.origin a.side a.domain v (fun i=>positions i 0 (prior++NativeBuildTerminalCatalog.abstractEntries back xs)) ∧
  v.mem (frame+24)=prior.length+xs.length

structure Input (back edit : Bool) (x : Layout) (stage : Stages) (bs : List Item) (ids : List ℕ)
    (h : Header) (majority : Key) (db : List Entry) (a : Parameters) (prior : List ErrataBuckets.Entry)
    (I : NatState→Prop) (s : NatState) (A : NatState→Prop) (V W Z : List Piece→NatState→Prop) : Prop where
  alloc : NativeErrataAllocateDepthSuffix.Input back x bs ids h majority db I s
  publish : ∀u,Image back x h majority bs[x.index]!.1 db u →
    NativeErrataPublishSuffix.Input back (cap x.σ) x.frame (Allocated h x.start db.length).links a
      prior (entries back x h majority bs[x.index]!.1 db) u
  build : ∀u (im : Image back x h majority bs[x.index]!.1 db u) v,
    Posted back x.frame a prior (entries back x h majority bs[x.index]!.1 db) v →
    (∀j,128 ≤ j → NativeErrataPublishRawHandle.Updating x.frame a prior db.length j → v.mem j=u.mem j) →
    NativeErrataSymbolHandlePass.Input back edit (cap x.σ) x.frame x.g db.length im.bank stage.preorder h.stride
      stage.raw stage.lower stage.same im.symbols im.order im.trace A V W Z v

def Spec : Prop :=
  (∀ (back edit : Bool) (x : Layout) (stage : Stages) (bs : List Item) (ids : List ℕ)
    (h : Header) (majority : Key) (db : List Entry) (a : Parameters) (prior : List ErrataBuckets.Entry)
    (I : NatState→Prop) (s : NatState) (A : NatState→Prop) (V W Z : List Piece→NatState→Prop),
    Input back edit x stage bs ids h majority db a prior I s A V W Z →
    ∃ (cost : ℕ) (u d : NatState) (im : Image back x h majority bs[x.index]!.1 db u),
      cost ≤ NativeErrataAllocateDepthSuffix.work back x h majority bs[x.index]!.1 db+14*db.length+17+
        NativeErrataSymbolHandlePass.work x.g db.length h.stride im.symbols im.trace ∧
      BEval (cap x.σ) (program back edit x stage) s cost d ∧
      Z (NativeErrataSymbolHandlePass.pieces x.g db.length im.symbols) d ∧ d.input=s.input ∧ d.output=s.output) ∧
  (∀ (back : Bool) (x : Layout) (h : Header) (ref : Key) (depth : ℕ) (db : List Entry) (u : NatState),
    NativeErrataDepthSuffixSymbols.Rows back ref depth (Allocated h x.start db.length) db u →
    NativeBuildTerminalCatalog.abstractEntries back (entries back x h ref depth db)=
      db.map (fun y=>(y.owner,(y.key.text back).drop depth))) ∧
  ∀back edit x stage,(program back edit x stage).room
end DynApproxIdx.Main.NativeErrataProcessDepthSuffix


