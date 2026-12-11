-- Prove2me | Definitions.hex_6e.hex_8e.Def_DynApproxIdx_Main_NativeErrataAllocateDepthSuffix
-- name    : DynApproxIdx_Main_NativeErrataAllocateDepthSuffix
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T21:16:51.276498+00:00
-- url     : https://prove2.me/theorems/6e8e1155-d9ae-5bf9-9bd7-f9e25d0853c5
-- title:
--   Allocate a suffix slab and build the actual symbol routing
-- statement:
--   The native program reads the depth bucket, allocates its descriptor bank, sets the symbol working header, and builds the exact symbol routing for the new suffix rows.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_6a.hex_1f.Def_DynApproxIdx_Main_NativeErrataDepthSuffixSymbols
import Definitions.hex_5e.hex_d7.Def_DynApproxIdx_Main_NativeErrataAllocatePayload
import Definitions.hex_0b.hex_72.Def_DynApproxIdx_Main_NativeErrataSuffixHeader
import Definitions.hex_ff.hex_87.Def_DynApproxIdx_Main_NativeErrataWithFrame

namespace DynApproxIdx.Main.NativeErrataAllocateDepthSuffix
open RangeTree.RAM
open NativeNumericFormation (wordsAt)
open NativeLexCatalogOrder (Key)
open NativePublishTerminalCatalog (Entry)
open NativeErrataPayloadInvoke (Header)
open NativeErrataAllocatePayload (Allocated limit)
open NativeErrataDepthSuffixSymbols (keys Rows Kept)
open NativePackedSymbolRouting (arenaEnd model ranks other projection buckets queue nodes)
open NativeErrataDivergenceEntries (rowAt vectorAt)
open NativeErrataRoutingBuild (Job data)
open WeightedGroups (Item mass)

structure Layout where
  σ : ℕ
  frame : ℕ
  spill : ℕ
  start : ℕ
  g : ℕ
  q : ℕ
  tmp : ℕ
  height : ℕ
  parts : ℕ
  table : ℕ
  original : ℕ
  bank : ℕ
  index : ℕ

def program (back : Bool) (x : Layout) := Cmd.seq NativeErrataBucketInput.program
  (.seq NativeErrataAllocatePayload.program (.seq NativeErrataSuffixHeader.program
    (NativeErrataWithFrame.program x.spill (NativeErrataDepthSuffixSymbols.program back))))

def Unchanged (x : Layout) (h : Header) (n j : ℕ) :=
  Kept x.g n x.tmp x.parts j ∧
  NativeErrataTransformDepthBucket.Apart j (rowAt h.rows h.written) (h.links+h.written)
    (vectorAt h.vectors h.stride h.written) h.stride h.scratch n

def work (back : Bool) (x : Layout) (h : Header) (majority : Key) (depth : ℕ) (db : List Entry) :=
  let n:=db.length
  let ts:=NativeErrataSymbolTags.values back 0 (keys back majority depth (Allocated h x.start n) db)
  let m:=model (cap x.σ) x.g ts
  (3*(18*h.stride+64)+12+15*x.parts+4*x.height+31)*n+80+
    NativeSortCatalog.Rate m n*Nat.clog 2 (max 1 n)+NativeGroupAndRouteNumericTags.work n

structure Image (back : Bool) (x : Layout) (h : Header) (majority : Key) (depth : ℕ) (db : List Entry) (u : NatState) where
  bank : ℕ
  order : List ℕ
  trace : List Job
  symbols : List Item
  frameReg : u.mem 63=x.frame
  control : u.mem (x.frame+32)=x.g ∧ u.mem (x.frame+34)=db.length ∧
    u.mem (x.frame+41)=(Allocated h x.start db.length).links ∧
    u.mem (x.frame+52)=limit x.start db.length h.stride
  selected : (bank=ranks x.g db.length ∨ bank=other x.g db.length) ∧ u.mem (x.g+13)=bank
  rankPerm : order.Perm (List.range db.length)
  rankOrder : order=NativeStableTagRanks.rankOrder
    (NativeErrataSymbolTags.values back 0 (keys back majority depth (Allocated h x.start db.length) db))
  rankWords : wordsAt u.mem bank order
  good : NativeErrataBuckets.Good symbols
  grouping : symbols=NativeGroupNumericTags.buckets (NativeTagProjection.values
    (NativeErrataSymbolTags.values back 0 (keys back majority depth (Allocated h x.start db.length) db)) order)
  bucketWords : wordsAt u.mem (buckets x.g db.length) (NativeErrataBuckets.records (projection x.g db.length) symbols)
  nodeWords : wordsAt u.mem (nodes x.g db.length)
    (NativeErrataRouting.image (nodes x.g db.length) (NativeErrataRoutingBuild.target symbols))
  visits : NativeErrataRoutingLog.Visits (projection x.g db.length) symbols
    [(NativeErrataRoutingBuild.rootTask symbols (nodes x.g db.length),NativeErrataRoutingBuild.target symbols)] trace
  traceLength : trace.length=2*symbols.length+1
  tracePerm : trace.Perm (NativeErrataRoutingLog.jobs (NativeErrataRoutingBuild.rootTask symbols (nodes x.g db.length))
    (NativeErrataRoutingBuild.target symbols))
  traceWords : wordsAt u.mem (queue x.g db.length) (data trace)
  shapes : ∀j∈trace,NativeErrataRoutingShape.Shape (projection x.g db.length) symbols j.1 j.2
  rows : Rows back majority depth (Allocated h x.start db.length) db u

structure Input (back : Bool) (x : Layout) (bs : List Item) (ids : List ℕ) (h : Header)
    (majority : Key) (db : List Entry) (I : NatState→Prop) (s : NatState) : Prop where
  read : NativeErrataBucketInput.Input (cap x.σ) x.table x.original x.bank x.index bs ids s
  limits : 128 ≤ x.frame ∧ x.frame+53 < cap x.σ ∧ x.frame+53 ≤ x.start ∧ 128 ≤ x.g ∧ x.g < cap x.σ
  count : db.length=bs[x.index]!.2 ∧ db.length<cap x.σ
  allocation : limit x.start db.length h.stride < cap x.σ ∧ h.stride < cap x.σ
  controls : s.mem 63=x.frame ∧ s.mem (x.frame+39)=x.g ∧ s.mem (x.frame+52)=x.start
  source : wordsAt s.mem (x.frame+12) h.words
  restrictions :
    x.frame+53 ≤ x.spill ∧ x.spill < cap x.σ ∧
    (∀j∈[x.spill,x.frame+32,x.frame+34,x.frame+41,x.frame+52],
      Unchanged x (Allocated h x.start db.length) db.length j) ∧
    (∀j∈[x.frame+32,x.frame+34,x.frame+41,x.frame+52],j≠x.spill)
  build : ∀u,u.mem 63=x.frame →
    wordsAt u.mem (x.frame+12) (Allocated h x.start db.length).words →
    u.mem (x.frame+32)=x.g → u.mem (x.frame+34)=db.length →
    u.mem (x.frame+41)=(Allocated h x.start db.length).links → u.mem (x.frame+52)=limit x.start db.length h.stride →
    NativeErrataDepthSuffixSymbols.Input back x.σ x.frame x.g x.q x.tmp x.height x.parts x.table x.original x.bank x.index
      bs ids (Allocated h x.start db.length) majority db I u

def Spec : Prop :=
  (∀ (back : Bool) (x : Layout) (bs : List Item) (ids : List ℕ) (h : Header) (majority : Key) (db : List Entry)
    (I : NatState→Prop) (s : NatState),Input back x bs ids h majority db I s →
    ∃ (cost : ℕ) (d : NatState),cost ≤ work back x h majority bs[x.index]!.1 db ∧
      BEval (cap x.σ) (program back x) s cost d ∧ Nonempty (Image back x h majority bs[x.index]!.1 db d) ∧
      d.input=s.input ∧ d.output=s.output) ∧
  ∀back x,(program back x).room
end DynApproxIdx.Main.NativeErrataAllocateDepthSuffix


