-- Prove2me | Definitions.hex_ec.hex_ab.Def_DynApproxIdx_Main_NativeOriginalOrderErrataRoot
-- name    : DynApproxIdx_Main_NativeOriginalOrderErrataRoot
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T20:38:51.926113+00:00
-- url     : https://prove2.me/theorems/ecab12d9-63de-5f2b-949e-c8b72ef1bf71
-- title:
--   Find the majority prefix in a sorted catalog view and build its stable original-order routing
-- statement:
--   A separate sorted view locates the physical majority key. The emitted ranked depth groups use the catalog order required by the abstract recursive construction.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_74.hex_8d.Def_DynApproxIdx_Main_NativePackedStableDepthRouting
import Definitions.hex_e0.hex_e5.Def_DynApproxIdx_Main_NativeErrataRebindMajority

namespace DynApproxIdx.Main.NativeOriginalOrderErrataRoot
open RangeTree.RAM
open NativeLexCatalogOrder (Key)
open NativeNumericFormation (wordsAt)
open NativeCompactMajorityStep (rawKeys)
open NativePackedSymbolRouting (arenaEnd model tags ranks other projection buckets queue nodes)

def program (back : Bool) :=
  Cmd.seq (NativeCompactMajorityControl.program back)
    (.seq NativeErrataRebindMajority.program (NativePackedStableDepthRouting.program back))

structure Input (back : Bool) (σ g h q sorted table pieces depth allowance parts : ℕ)
    (name : ParseSymbol→ℕ) (inv : ℕ→ParseSymbol) (xs ys : List Key) (I : NatState→Prop) (s : NatState) : Prop where
  majority : NativeCompactMajorityControl.Input back σ g h q sorted pieces depth allowance parts name inv ys I s
  sameRows : xs.Perm ys
  rows : 0 < xs.length
  decode : ∀u,I u → ∀ rank keep x,ys[rank]?=some x → u.mem (g+20)=rank → u.mem (g+22)=keep →
    (x.text back).take keep=MajorityReference.heavy (rawKeys back xs).toList →
    ∃ row,NativeErrataRebindMajority.Input (cap σ) g sorted table rank xs.length row u ∧
      ∀v,v.mem 6=g → v.mem (g+24)=table → v.mem (g+20)=xs.length → v.mem (table+xs.length)=row →
        (∀ j,j≠60 → j≠g+24 → j≠g+20 → j≠table+xs.length → v.mem j=u.mem j) →
        ∃ J : NatState→Prop,
          NativePackedStableDepthRouting.Input back σ g h q table xs.length keep pieces depth parts name inv x xs J v

def Spec : Prop :=
  (∀ (back : Bool) (σ g h q sorted table pieces depth allowance parts : ℕ)
    (name : ParseSymbol→ℕ) (inv : ℕ→ParseSymbol) (xs ys : List Key) (I : NatState→Prop) (s : NatState),
    Input back σ g h q sorted table pieces depth allowance parts name inv xs ys I s →
    let n:=xs.length
    let r:=MajorityReference.heavy (rawKeys back xs).toList
    let ts:=xs.map (fun x=>ErrataDivergence.lcp r (x.text back))
    let m:=model (cap σ) g ts
    ∃ (cost base rank keep : ℕ) (x : Key) (d : NatState) (order : List ℕ) (trace : List NativeErrataRoutingBuild.Job),
      let keys:=NativeTagProjection.values ts order
      let bs:=NativeGroupNumericTags.buckets keys
      cost ≤ NativeCompactMajorityControl.work n pieces parts allowance+4+NativeErrataDepthTags.work n pieces parts+
        28+6*n+NativeSortCatalog.Rate m n*Nat.clog 2 (max 1 n)+NativeGroupAndRouteNumericTags.work n ∧
      BEval (cap σ) (program back) s cost d ∧
      ys[rank]?=some x ∧ (x.text back).take keep=r ∧ d.mem (g+20)=n ∧ d.mem (g+22)=keep ∧ d.mem (g+24)=table ∧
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
      ∀ j,128 ≤ j → (j < g ∨ arenaEnd g n ≤ j) → NativeCompactMajorityStep.Held g h q j →
        NativeErrataDepthTags.Held g h q (tags g) n j →
        j≠g+24 → j≠g+20 → j≠table+n → d.mem j=s.mem j) ∧
  ∀back,(program back).room
end DynApproxIdx.Main.NativeOriginalOrderErrataRoot


