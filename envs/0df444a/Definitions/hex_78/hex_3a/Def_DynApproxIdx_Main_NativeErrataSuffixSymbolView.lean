-- Prove2me | Definitions.hex_78.hex_3a.Def_DynApproxIdx_Main_NativeErrataSuffixSymbolView
-- name    : DynApproxIdx_Main_NativeErrataSuffixSymbolView
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T20:39:06.662886+00:00
-- url     : https://prove2.me/theorems/783a3f8b-a47e-55ac-b374-af4cbf5a3d84
-- title:
--   Build stable symbol routing from an actual suffix descriptor array
-- statement:
--   Uses the physical produced suffix count to form a dense rank view, then scans the suffix descriptors and builds exact symbol buckets.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_b9.hex_fa.Def_DynApproxIdx_Main_NativePackedStableSymbolRouting
import Definitions.hex_f6.hex_c8.Def_DynApproxIdx_Main_NativeErrataCallFrame

namespace DynApproxIdx.Main.NativeErrataSuffixSymbolView
open RangeTree.RAM
open RangeTree.RAM.Expr (reg)
open NativeLexCatalogOrder (Key)
open NativePackedSymbolRouting (arenaEnd model layout tags ranks other projection buckets queue nodes)
open NativeRopePrefix (value)
open NativeNumericFormation (wordsAt)

open RangeTree.RAM.Expr (reg)

def publish := cmds [.set 9 (reg 50),.set 11 0,.set 13 (reg 47+36),.set 8 (reg 13+reg 9),.set 17 (reg 8),.set 1 (reg 9)]
def launch := Cmd.seq (NativeErrataCallFrame.restore 39 [47,12,10]) (.seq publish NativeDenseRanks.program)
def program (back : Bool) := Cmd.seq launch (NativePackedStableSymbolRouting.program back)

def Ready (g tmp table n : ℕ) (u : NatState) : Prop :=
  u.mem 47=g ∧ u.mem 12=tmp ∧ u.mem 10=table ∧ u.mem 9=n ∧ u.mem 11=0 ∧ u.mem 13=tags g ∧
  u.mem 8=ranks g n ∧ wordsAt u.mem (ranks g n) (List.range n)

structure Input (back : Bool) (σ frame g q table tmp height parts : ℕ) (ks : List Key) (s : NatState) : Prop where
  frameFit : 128 ≤ frame ∧ frame+42 < cap σ
  base : 128 ≤ g
  arena : arenaEnd g ks.length < cap σ
  tableFit : tmp < cap σ ∧ table < cap σ
  ready : s.mem 63=frame ∧ s.mem 50=ks.length ∧ wordsAt s.mem (frame+39) [g,tmp,table]
  decode : ∀u,Ready g tmp table ks.length u →
    (∀j,128 ≤ j → (j < ranks g ks.length ∨ ranks g ks.length+ks.length ≤ j) → u.mem j=s.mem j) →
    NativePackedStableSymbolRouting.Input back σ g q (ranks g ks.length) table tmp 0 height parts ks u

def Spec : Prop :=
  (∀ (back : Bool) (σ frame g q table tmp height parts : ℕ) (ks : List Key) (s : NatState),
    Input back σ frame g q table tmp height parts ks s →
    let n:=ks.length
    let ts:=NativeErrataSymbolTags.values back 0 ks
    let m:=model (cap σ) g ts
    ∃ (cost base : ℕ) (d : NatState) (order : List ℕ) (trace : List NativeErrataRoutingBuild.Job),
      let keys:=NativeTagProjection.values ts order
      let bs:=NativeGroupNumericTags.buckets keys
      cost ≤ (15*parts+4*height+31)*n+39+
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
end DynApproxIdx.Main.NativeErrataSuffixSymbolView


