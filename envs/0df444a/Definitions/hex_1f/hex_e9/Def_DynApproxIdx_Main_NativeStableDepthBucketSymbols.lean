-- Prove2me | Definitions.hex_1f.hex_e9.Def_DynApproxIdx_Main_NativeStableDepthBucketSymbols
-- name    : DynApproxIdx_Main_NativeStableDepthBucketSymbols
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T20:39:02.978776+00:00
-- url     : https://prove2.me/theorems/1fe9bd7a-441f-5514-a5fd-5b744fb473a6
-- title:
--   Build exact symbol routing from an actual depth bucket
-- statement:
--   The program reads the depth bucket’s rank window and divergence depth from physical memory, then constructs stable symbol buckets and logs their routing tasks.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_b9.hex_fa.Def_DynApproxIdx_Main_NativePackedStableSymbolRouting
import Definitions.hex_ad.hex_2f.Def_DynApproxIdx_Main_NativeErrataBucketInput

namespace DynApproxIdx.Main.NativeStableDepthBucketSymbols
open RangeTree.RAM
open RangeTree.RAM.Expr (reg)
open NativeLexCatalogOrder (Key)
open NativePackedSymbolRouting (arenaEnd model layout tags ranks other projection buckets queue nodes)
open NativeRopePrefix (value)
open NativeNumericFormation (wordsAt)

open WeightedGroups (Item mass)

def program (back : Bool) :=
  Cmd.seq NativeErrataBucketInput.program (NativePackedStableSymbolRouting.program back)

def Ready (g bank i : ℕ) (bs : List Item) (ids : List ℕ) (s u : NatState) : Prop :=
  let group:=(ids.drop (mass (bs.take i))).take bs[i]!.2
  u.mem 8=bank+mass (bs.take i) ∧ u.mem 9=group.length ∧ u.mem 11=bs[i]!.1 ∧ u.mem 47=g ∧
  wordsAt u.mem (bank+mass (bs.take i)) group ∧
  ∀ j,j∉NativeErrataBucketInput.scratch → u.mem j=s.mem j

structure Input (back : Bool) (σ g q parent tmp height parts bucketTable start bank i : ℕ)
    (bs : List Item) (ids : List ℕ) (ks : List Key) (s : NatState) : Prop where
  bucket : NativeErrataBucketInput.Input (cap σ) bucketTable start bank i bs ids s
  base : s.mem 47=g
  ready : ∀u,Ready g bank i bs ids s u →
    NativePackedStableSymbolRouting.Input back σ g q (bank+mass (bs.take i)) parent tmp bs[i]!.1 height parts ks u

def Spec : Prop :=
  (∀ (back : Bool) (σ g q parent tmp height parts bucketTable start bank i : ℕ)
    (bs : List Item) (ids : List ℕ) (ks : List Key) (s : NatState),
    Input back σ g q parent tmp height parts bucketTable start bank i bs ids ks s →
    let n:=ks.length
    let ts:=NativeErrataSymbolTags.values back bs[i]!.1 ks
    let m:=model (cap σ) g ts
    ∃ (cost base : ℕ) (d : NatState) (order : List ℕ) (trace : List NativeErrataRoutingBuild.Job),
      let keys:=NativeTagProjection.values ts order
      let sym:=NativeGroupNumericTags.buckets keys
      cost ≤ (15*parts+4*height+28)*n+32+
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
      d.input=s.input ∧ d.output=s.output ∧
      ∀ j,128 ≤ j → (j < g ∨ arenaEnd g n ≤ j) → (j < tmp ∨ tmp+6*parts ≤ j) → d.mem j=s.mem j) ∧
  ∀back,(program back).room
end DynApproxIdx.Main.NativeStableDepthBucketSymbols


