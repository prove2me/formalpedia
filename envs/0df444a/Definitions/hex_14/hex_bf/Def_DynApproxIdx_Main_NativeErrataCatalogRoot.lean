-- Prove2me | Definitions.hex_14.hex_bf.Def_DynApproxIdx_Main_NativeErrataCatalogRoot
-- name    : DynApproxIdx_Main_NativeErrataCatalogRoot
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T18:15:36.07821+00:00
-- url     : https://prove2.me/theorems/14bfebc2-8bfb-5b8a-9deb-88f2ede02dd7
-- title:
--   Build the physical majority and depth routing for a compact catalog
-- statement:
--   The RAM finds the exact compact majority reference, tags all catalog rows against it, and publishes the selected rank bank and weighted routing data.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_96.hex_e8.Def_DynApproxIdx_Main_NativePackedDepthRouting

namespace DynApproxIdx.Main.NativeErrataCatalogRoot
open RangeTree.RAM
open NativeLexCatalogOrder (Key)
open NativeNumericFormation (wordsAt)
open NativeCompactMajorityStep (rawKeys)
open NativePackedSymbolRouting (arenaEnd model tags ranks other projection buckets queue nodes)

def program (back : Bool) :=
  Cmd.seq (NativeCompactMajorityControl.program back) (NativePackedDepthRouting.program back)

structure Input (back : Bool) (σ g h q table pieces depth allowance parts : ℕ)
    (name : ParseSymbol→ℕ) (inv : ℕ→ParseSymbol) (ys : List Key) (I : NatState→Prop) (s : NatState) : Prop where
  majority : NativeCompactMajorityControl.Input back σ g h q table pieces depth allowance parts name inv ys I s
  rows : 0 < ys.length
  decode : ∀u,I u → ∀ rank keep x,ys[rank]?=some x → u.mem (g+20)=rank → u.mem (g+22)=keep →
    (x.text back).take keep=MajorityReference.heavy (rawKeys back ys).toList →
    ∃ J : NatState→Prop,
      NativePackedDepthRouting.Input back σ g h q table rank keep pieces depth parts name inv x ys J u

def Spec : Prop :=
  (∀ (back : Bool) (σ g h q table pieces depth allowance parts : ℕ)
    (name : ParseSymbol→ℕ) (inv : ℕ→ParseSymbol) (ys : List Key) (I : NatState→Prop) (s : NatState),
    Input back σ g h q table pieces depth allowance parts name inv ys I s →
    let n:=ys.length
    let r:=MajorityReference.heavy (rawKeys back ys).toList
    let ts:=ys.map (fun x=>ErrataDivergence.lcp r (x.text back))
    let m:=model (cap σ) g ts
    ∃ (cost base rank keep : ℕ) (x : Key) (d : NatState) (order : List ℕ),
      let keys:=NativeTagProjection.values ts order
      let bs:=NativeGroupNumericTags.buckets keys
      cost ≤ NativeCompactMajorityControl.work n pieces parts allowance+NativeErrataDepthTags.work n pieces parts+
        28+6*n+NativeSortCatalog.Rate m n*Nat.clog 2 (max 1 n)+NativeGroupAndRouteNumericTags.work n ∧
      BEval (cap σ) (program back) s cost d ∧
      ys[rank]?=some x ∧ (x.text back).take keep=r ∧ d.mem (g+20)=rank ∧ d.mem (g+22)=keep ∧
      (base=ranks g n ∨ base=other g n) ∧ d.mem (g+13)=base ∧ order.Perm (List.range n) ∧ wordsAt d.mem base order ∧
      NativeErrataBuckets.Good bs ∧ NativeErrataBuckets.tags bs=keys ∧
      wordsAt d.mem (buckets g n) (NativeErrataBuckets.records (projection g n) bs) ∧
      wordsAt d.mem (nodes g n) (NativeErrataRouting.image (nodes g n) (NativeErrataRoutingBuild.target bs)) ∧
      d.input=s.input ∧ d.output=s.output ∧
      ∀ j,128 ≤ j → (j < g ∨ arenaEnd g n ≤ j) → NativeCompactMajorityStep.Held g h q j →
        NativeErrataDepthTags.Held g h q (tags g) n j → d.mem j=s.mem j) ∧
  ∀back,(program back).room
end DynApproxIdx.Main.NativeErrataCatalogRoot


