-- Prove2me | Definitions.hex_96.hex_e8.Def_DynApproxIdx_Main_NativePackedDepthRouting
-- name    : DynApproxIdx_Main_NativePackedDepthRouting
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T18:12:50.475274+00:00
-- url     : https://prove2.me/theorems/96e8f26d-6e06-5131-891b-316a102bc884
-- title:
--   Build the physical depth routing directly from a compact catalog
-- statement:
--   The RAM tags the catalog against the retained majority reference and builds a weighted index of the resulting rank groups.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_a4.hex_ad.Def_DynApproxIdx_Main_NativePackedTagRouting
import Definitions.hex_af.hex_7a.Def_DynApproxIdx_Main_NativeErrataDepthTags

namespace DynApproxIdx.Main.NativePackedDepthRouting
open RangeTree.RAM
open RangeTree.RAM.Expr (reg)
open NativeLexCatalogOrder (Key)
open NativePackedSymbolRouting (arenaEnd model layout tags ranks other projection buckets queue nodes)
open NativeRopePrefix (value)
open NativeNumericFormation (wordsAt)

def launch := cmds [.set 47 (reg 6),.set 9 (value 25)]
def program (back : Bool) :=
  Cmd.seq (NativeErrataDepthTags.program back) (.seq launch NativePackedTagRouting.program)

structure Input (back : Bool) (σ g h q table ref keep probe depth parts : ℕ)
    (name : ParseSymbol→ℕ) (inv : ℕ→ParseSymbol) (x : Key) (ys : List Key) (I : NatState→Prop) (s : NatState) : Prop where
  tagsInput : NativeErrataDepthTags.Input back σ g h q table (tags g) ref keep probe depth parts name inv x ys I s
  rows : 0 < ys.length
  keepFit : keep < cap σ
  arena : arenaEnd g ys.length < cap σ
  control : ∀j∈([g+20,g+22,g+24] : List ℕ),NativeErrataDepthTags.Held g h q (tags g) ys.length j

def Spec : Prop :=
  (∀ (back : Bool) (σ g h q table ref keep probe depth parts : ℕ)
    (name : ParseSymbol→ℕ) (inv : ℕ→ParseSymbol) (x : Key) (ys : List Key) (I : NatState→Prop) (s : NatState),
    Input back σ g h q table ref keep probe depth parts name inv x ys I s →
    let n:=ys.length
    let ts:=ys.map (NativeErrataDepthTag.tag back x keep)
    let m:=model (cap σ) g ts
    ∃ (cost base : ℕ) (d : NatState) (order : List ℕ),
      let keys:=NativeTagProjection.values ts order
      let bs:=NativeGroupNumericTags.buckets keys
      cost ≤ NativeErrataDepthTags.work n probe parts+28+6*n+
        NativeSortCatalog.Rate m n*Nat.clog 2 (max 1 n)+NativeGroupAndRouteNumericTags.work n ∧
      BEval (cap σ) (program back) s cost d ∧
      (base=ranks g n ∨ base=other g n) ∧ d.mem (g+13)=base ∧ order.Perm (List.range n) ∧ wordsAt d.mem base order ∧
      NativeErrataBuckets.Good bs ∧ NativeErrataBuckets.tags bs=keys ∧
      wordsAt d.mem (buckets g n) (NativeErrataBuckets.records (projection g n) bs) ∧
      wordsAt d.mem (nodes g n) (NativeErrataRouting.image (nodes g n) (NativeErrataRoutingBuild.target bs)) ∧
      d.input=s.input ∧ d.output=s.output ∧
      (∀j∈([g+20,g+22,g+24] : List ℕ),d.mem j=s.mem j) ∧
      ∀ j,128 ≤ j → (j < g ∨ arenaEnd g n ≤ j) → NativeErrataDepthTags.Held g h q (tags g) n j → d.mem j=s.mem j) ∧
  ∀back,(program back).room
end DynApproxIdx.Main.NativePackedDepthRouting


