-- Prove2me | Definitions.hex_02.hex_e8.Def_DynApproxIdx_Main_NativeDepthBucketSymbols
-- name    : DynApproxIdx_Main_NativeDepthBucketSymbols
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T18:14:53.790897+00:00
-- url     : https://prove2.me/theorems/02e8272b-0246-5543-96cb-dc32073b4126
-- title:
--   Build weighted symbol routing straight from a physical depth bucket
-- statement:
--   The RAM reads the chosen bucket rank range, initializes a fresh routing header and publishes the weighted symbol routing and final rank bank.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_f2.hex_53.Def_DynApproxIdx_Main_NativePackedRoutingHeader
import Definitions.hex_ad.hex_2f.Def_DynApproxIdx_Main_NativeErrataBucketInput

namespace DynApproxIdx.Main.NativeDepthBucketSymbols
open RangeTree.RAM
open NativeLexCatalogOrder (Key)
open NativeNumericFormation (wordsAt)
open NativePackedSymbolRouting (arenaEnd model layout tags ranks other projection buckets queue nodes)
open WeightedGroups (Item mass)

def program (back : Bool) :=
  Cmd.seq NativeErrataBucketInput.program (.seq NativePackedRoutingHeader.program (NativePackedSymbolRouting.program back))
def routingTag (back : Bool) (x : Key) (depth : ℕ) := NativeErrataSymbolTagStep.tag back depth x

def BeforeRouting (R g bank i : ℕ) (bs : List Item) (ids : List ℕ) (s u : NatState) : Prop :=
  let group:=(ids.drop (mass (bs.take i))).take bs[i]!.2
  u.mem 8=bank+mass (bs.take i) ∧ u.mem 9=group.length ∧ u.mem 11=bs[i]!.1 ∧ u.mem 47=g ∧
  layout g group.length u ∧ wordsAt u.mem (bank+mass (bs.take i)) group ∧
  ∀ j,j∉NativeErrataBucketInput.scratch → (j < g+13 ∨ g+36 ≤ j) → u.mem j=s.mem j

structure Input (back : Bool) (σ g q parent tmp height parts bucketTable start bank i : ℕ)
    (bs : List Item) (ids : List ℕ) (group : List Key) (s : NatState) : Prop where
  bucket : NativeErrataBucketInput.Input (cap σ) bucketTable start bank i bs ids s
  gLo : 128 ≤ g
  gFit : arenaEnd g bs[i]!.2 < cap σ
  gReg : s.mem 47=g
  ranksApart : bank+ids.length ≤ g+13 ∨ g+36 ≤ bank
  size : group.length=bs[i]!.2
  ready : ∀u,BeforeRouting (cap σ) g bank i bs ids s u →
    NativePackedSymbolRouting.Input back σ g q (bank+mass (bs.take i)) parent tmp bs[i]!.1 height parts group u

def Spec : Prop :=
  (∀ (back : Bool) (σ g q parent tmp height parts bucketTable start bank i : ℕ)
    (bs : List Item) (ids : List ℕ) (group : List Key) (s : NatState),
    Input back σ g q parent tmp height parts bucketTable start bank i bs ids group s →
    let n:=group.length
    let ts:=NativeErrataSymbolTags.values back bs[i]!.1 group
    let m:=model (cap σ) g ts
    ∃ (cost base : ℕ) (d : NatState) (order : List ℕ),
      let keys:=NativeTagProjection.values ts order
      let sym:=NativeGroupNumericTags.buckets keys
      cost ≤ (15*parts+4*height+30)*n+34+NativeSortCatalog.Rate m n*Nat.clog 2 (max 1 n)+
        NativeGroupAndRouteNumericTags.work n ∧
      BEval (cap σ) (program back) s cost d ∧
      (base=ranks g n ∨ base=other g n) ∧ d.mem (g+13)=base ∧ order.Perm (List.range n) ∧ wordsAt d.mem base order ∧
      NativeErrataBuckets.Good sym ∧ NativeErrataBuckets.tags sym=keys ∧
      wordsAt d.mem (buckets g n) (NativeErrataBuckets.records (projection g n) sym) ∧
      wordsAt d.mem (nodes g n) (NativeErrataRouting.image (nodes g n) (NativeErrataRoutingBuild.target sym)) ∧
      d.input=s.input ∧ d.output=s.output ∧
      ∀ j,128 ≤ j → (j < g ∨ arenaEnd g n ≤ j) → (j < tmp ∨ tmp+6*parts ≤ j) → d.mem j=s.mem j) ∧
  ∀back,(program back).room
end DynApproxIdx.Main.NativeDepthBucketSymbols


