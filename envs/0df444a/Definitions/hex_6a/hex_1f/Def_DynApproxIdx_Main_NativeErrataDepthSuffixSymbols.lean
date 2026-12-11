-- Prove2me | Definitions.hex_6a.hex_1f.Def_DynApproxIdx_Main_NativeErrataDepthSuffixSymbols
-- name    : DynApproxIdx_Main_NativeErrataDepthSuffixSymbols
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T20:42:38.748244+00:00
-- url     : https://prove2.me/theorems/6a1f42b0-06f3-5166-9260-0a019262fb6e
-- title:
--   Materialize actual depth suffix rows and route their symbols
-- statement:
--   Reads the weighted depth bucket, writes its exact suffix descriptors, and builds the stable symbol routing and recursive task log for those same rows.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_b9.hex_fa.Def_DynApproxIdx_Main_NativePackedStableSymbolRouting
import Definitions.hex_5b.hex_eb.Def_DynApproxIdx_Main_NativeErrataSuffixSpan
import Definitions.hex_78.hex_3a.Def_DynApproxIdx_Main_NativeErrataSuffixSymbolView
import Definitions.hex_7a.hex_94.Def_DynApproxIdx_Main_NativeErrataPhysicalBucketContents

namespace DynApproxIdx.Main.NativeErrataDepthSuffixSymbols
open RangeTree.RAM
open NativeLexCatalogOrder (Key)
open NativeNumericFormation (wordsAt)
open NativePackedSymbolRouting (arenaEnd model layout tags ranks other projection buckets queue nodes)
open NativePublishTerminalCatalog (Entry)
open NativeErrataPayloadInvoke (Header)
open NativeErrataDivergenceEntries (rowAt vectorAt makeEntry)
open NativeErrataPhysicalBucketContents (pick)
open WeightedGroups (Item mass)

def program (back : Bool) := Cmd.seq NativeErrataBucketInput.program
  (.seq (NativeErrataSuffixSpan.program back) (NativeErrataSuffixSymbolView.program back))

def entry (back : Bool) (ref : Key) (x : Entry) (depth : ℕ) (h : Header) (i : ℕ) :=
  makeEntry back ref x depth (rowAt h.rows h.written) (vectorAt h.vectors h.stride h.written) h.stride i .suffix

def keys (back : Bool) (ref : Key) (depth : ℕ) (h : Header) (db : List Entry) :=
  (List.range db.length).map fun i=>(entry back ref (pick db i) depth h i).key

def Rows (back : Bool) (ref : Key) (depth : ℕ) (h : Header) (db : List Entry) (s : NatState) : Prop :=
  wordsAt s.mem (h.links+h.written) ((List.range db.length).map (rowAt (rowAt h.rows h.written))) ∧
  ∀ (i : ℕ) (x : Entry),db[i]?=some x → let y:=entry back ref x depth h i
    wordsAt s.mem y.key.descriptor (y.descriptor back) ∧
    wordsAt s.mem y.key.vector (NativeCatalogSliceWindow.data y.key.slices) ∧
    y.key.text back=(x.key.text back).drop depth ∧ y.owner=x.owner

def Kept (g n tmp parts j : ℕ) := (j < g ∨ arenaEnd g n ≤ j) ∧ (j < tmp ∨ tmp+6*parts ≤ j)

structure Input (back : Bool) (σ frame g q tmp height parts bucketTable start bank index : ℕ)
    (bs : List Item) (ids : List ℕ) (h : Header) (ref : Key) (db : List Entry)
    (I : NatState→Prop) (s : NatState) : Prop where
  bucket : NativeErrataBucketInput.Input (cap σ) bucketTable start bank index bs ids s
  afterBucket : ∀u,u.mem 8=bank+mass (bs.take index) → u.mem 9=bs[index]!.2 → u.mem 11=bs[index]!.1 →
    (∀j,j∉NativeErrataBucketInput.scratch → u.mem j=s.mem j) →
    NativeErrataSuffixSpan.Input back (cap σ) frame (bank+mass (bs.take index)) bs[index]!.1 h ref db I u
  size : db.length=bs[index]!.2
  afterSuffix : ∀v,v.mem 50=db.length → v.mem 63=frame → I v → Rows back ref bs[index]!.1 h db v →
    (∀j,128 ≤ j → NativeErrataTransformDepthBucket.Apart j (rowAt h.rows h.written) (h.links+h.written)
      (vectorAt h.vectors h.stride h.written) h.stride h.scratch db.length → v.mem j=s.mem j) →
    NativeErrataSuffixSymbolView.Input back σ frame g q (h.links+h.written) tmp height parts (keys back ref bs[index]!.1 h db) v
  preserveRefs : ∀j < db.length,128 ≤ h.links+h.written+j ∧ Kept g db.length tmp parts (h.links+h.written+j)
  preserveRows : ∀ (i : ℕ) (x : Entry),db[i]?=some x →
    let y:=entry back ref x bs[index]!.1 h i
    (∀ j < (y.descriptor back).length,128 ≤ y.key.descriptor+j ∧ Kept g db.length tmp parts (y.key.descriptor+j)) ∧
    ∀ j < (NativeCatalogSliceWindow.data y.key.slices).length,128 ≤ y.key.vector+j ∧ Kept g db.length tmp parts (y.key.vector+j)

def Spec : Prop :=
  (∀ (back : Bool) (σ frame g q tmp height parts bucketTable start bank index : ℕ)
    (bs : List Item) (ids : List ℕ) (h : Header) (ref : Key) (db : List Entry) (I : NatState→Prop) (s : NatState),
    Input back σ frame g q tmp height parts bucketTable start bank index bs ids h ref db I s →
    let n:=db.length
    let ks:=keys back ref bs[index]!.1 h db
    let ts:=NativeErrataSymbolTags.values back 0 ks
    let m:=model (cap σ) g ts
    ∃ (cost base : ℕ) (d : NatState) (order : List ℕ) (trace : List NativeErrataRoutingBuild.Job),
      let keys:=NativeTagProjection.values ts order
      let sym:=NativeGroupNumericTags.buckets keys
      cost ≤ (3*(18*h.stride+64)+12+15*parts+4*height+31)*n+61+
        NativeSortCatalog.Rate m n*Nat.clog 2 (max 1 n)+NativeGroupAndRouteNumericTags.work n ∧
      BEval (cap σ) (program back) s cost d ∧
      (base=ranks g n ∨ base=other g n) ∧ d.mem (g+13)=base ∧ order.Perm (List.range n) ∧ order=NativeStableTagRanks.rankOrder ts ∧ wordsAt d.mem base order ∧
      NativeErrataBuckets.Good sym ∧ NativeErrataBuckets.tags sym=keys ∧
      wordsAt d.mem (buckets g n) (NativeErrataBuckets.records (projection g n) sym) ∧
      wordsAt d.mem (nodes g n) (NativeErrataRouting.image (nodes g n) (NativeErrataRoutingBuild.target sym)) ∧
      NativeErrataRoutingLog.Visits (projection g n) sym
        [(NativeErrataRoutingBuild.rootTask sym (nodes g n),NativeErrataRoutingBuild.target sym)] trace ∧
      trace.length=2*sym.length+1 ∧
      trace.Perm (NativeErrataRoutingLog.jobs (NativeErrataRoutingBuild.rootTask sym (nodes g n)) (NativeErrataRoutingBuild.target sym)) ∧
      wordsAt d.mem (queue g n) (NativeErrataRoutingBuild.data trace) ∧
      (∀j∈trace,NativeErrataRoutingShape.Shape (projection g n) sym j.1 j.2) ∧
      Rows back ref bs[index]!.1 h db d ∧
      d.input=s.input ∧ d.output=s.output ∧
      ∀ j,128 ≤ j → (j < g ∨ arenaEnd g n ≤ j) → (j < tmp ∨ tmp+6*parts ≤ j) →
        NativeErrataTransformDepthBucket.Apart j (rowAt h.rows h.written) (h.links+h.written)
          (vectorAt h.vectors h.stride h.written) h.stride h.scratch n → d.mem j=s.mem j) ∧
  ∀back,(program back).room
end DynApproxIdx.Main.NativeErrataDepthSuffixSymbols


