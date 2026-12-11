-- Prove2me | Definitions.hex_b9.hex_fa.Def_DynApproxIdx_Main_NativePackedStableSymbolRouting
-- name    : DynApproxIdx_Main_NativePackedStableSymbolRouting
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T20:37:14.683982+00:00
-- url     : https://prove2.me/theorems/b9fa9a1e-d07e-531c-b094-bfa7c846d0e5
-- title:
--   Build an exact stable physical symbol routing for a compact suffix catalog
-- statement:
--   The native program emits all next-symbol tags including the exhausted marker, then builds stable weighted buckets, nodes and the physical task log.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_89.hex_8e.Def_DynApproxIdx_Main_NativePackedStableTagRouting

namespace DynApproxIdx.Main.NativePackedStableSymbolRouting
open RangeTree.RAM
open RangeTree.RAM.Expr (reg)
open NativeLexCatalogOrder (Key)
open NativePackedSymbolRouting (arenaEnd model layout tags ranks other projection buckets queue nodes)
open NativeRopePrefix (value)
open NativeNumericFormation (wordsAt)

def program (back : Bool) :=
  Cmd.seq (NativeErrataSymbolTags.program back) NativePackedStableTagRouting.program

structure Input (back : Bool) (σ g q ordered table tmp depth height parts : ℕ) (ks : List Key) (s : NatState) : Prop where
  group : NativeErrataSymbolTags.Input back (cap σ) q ordered table tmp (tags g) depth height parts ks s
  low : 128 ≤ g
  nonempty : 0 < ks.length
  arena : arenaEnd g ks.length < cap σ
  separate : tmp+6*parts ≤ g ∨ arenaEnd g ks.length ≤ tmp
  base : s.mem 47=g

def Spec : Prop :=
  (∀ (back : Bool) (σ g q ordered table tmp depth height parts : ℕ) (ks : List Key) (s : NatState),
    Input back σ g q ordered table tmp depth height parts ks s →
    let n:=ks.length
    let ts:=NativeErrataSymbolTags.values back depth ks
    let m:=model (cap σ) g ts
    ∃ (cost base : ℕ) (d : NatState) (order : List ℕ) (trace : List NativeErrataRoutingBuild.Job),
      let keys:=NativeTagProjection.values ts order
      let bs:=NativeGroupNumericTags.buckets keys
      cost ≤ (15*parts+4*height+28)*n+28+
        NativeSortCatalog.Rate m n*Nat.clog 2 (max 1 n)+NativeGroupAndRouteNumericTags.work n ∧
      BEval (cap σ) (program back) s cost d ∧
      (base=ranks g n ∨ base=other g n) ∧ d.mem (g+13)=base ∧ order.Perm (List.range n) ∧ order=NativeStableTagRanks.rankOrder ts ∧ wordsAt d.mem base order ∧
      NativeErrataBuckets.Good bs ∧ NativeErrataBuckets.tags bs=keys ∧
      wordsAt d.mem (buckets g n) (NativeErrataBuckets.records (projection g n) bs) ∧
      wordsAt d.mem (nodes g n) (NativeErrataRouting.image (nodes g n) (NativeErrataRoutingBuild.target bs)) ∧
      NativeErrataRoutingLog.Visits (projection g n) bs
        [(NativeErrataRoutingBuild.rootTask bs (nodes g n),NativeErrataRoutingBuild.target bs)] trace ∧
      trace.length=2*bs.length+1 ∧
      trace.Perm (NativeErrataRoutingLog.jobs (NativeErrataRoutingBuild.rootTask bs (nodes g n)) (NativeErrataRoutingBuild.target bs)) ∧
      wordsAt d.mem (queue g n) (NativeErrataRoutingBuild.data trace) ∧
      (∀j∈trace,NativeErrataRoutingShape.Shape (projection g n) bs j.1 j.2) ∧
      d.input=s.input ∧ d.output=s.output ∧
      ∀ j,128 ≤ j → (j < g ∨ arenaEnd g n ≤ j) → (j < tmp ∨ tmp+6*parts ≤ j) → d.mem j=s.mem j) ∧
  ∀back,(program back).room
end DynApproxIdx.Main.NativePackedStableSymbolRouting


