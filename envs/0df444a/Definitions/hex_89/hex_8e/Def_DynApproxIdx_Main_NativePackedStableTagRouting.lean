-- Prove2me | Definitions.hex_89.hex_8e.Def_DynApproxIdx_Main_NativePackedStableTagRouting
-- name    : DynApproxIdx_Main_NativePackedStableTagRouting
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T20:35:35.576967+00:00
-- url     : https://prove2.me/theorems/898ee59c-9f49-5fd3-88b8-86c5e792de9c
-- title:
--   Build the exact stable packed routing and its recursive task records
-- statement:
--   The packed pipeline builds the exact stable rank order, weighted buckets and node image. It also exposes the complete physical task list.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_f2.hex_53.Def_DynApproxIdx_Main_NativePackedRoutingHeader
import Definitions.hex_bc.hex_d3.Def_DynApproxIdx_Main_NativeStableNumericRouteLog
import Definitions.hex_44.hex_98.Def_DynApproxIdx_Main_NativeStableTagRanks

namespace DynApproxIdx.Main.NativePackedStableTagRouting
open RangeTree.RAM
open NativePackedSymbolRouting (arenaEnd model layout tags ranks other projection buckets queue nodes)
open NativeNumericFormation (wordsAt)

def program := Cmd.seq NativePackedRoutingHeader.program
  (.seq NativePackedSymbolRouting.prepare (.seq NativeDenseRanks.program NativeBuildDepthRouting.program))

def Spec : Prop :=
  (∀ (σ g : ℕ) (ts : List ℕ) (s : NatState),
    let n:=ts.length
    let m:=model (cap σ) g ts
    128 ≤ g → 0 < n → arenaEnd g n < cap σ → s.mem 47=g → s.mem 9=n →
    wordsAt s.mem (tags g) ts → (∀ a∈ts,a < cap σ) →
    ∃ (cost base : ℕ) (d : NatState) (order : List ℕ) (trace : List NativeErrataRoutingBuild.Job),
      let keys:=NativeTagProjection.values ts order
      let bs:=NativeGroupNumericTags.buckets keys
      cost ≤ 26+6*n+NativeSortCatalog.Rate m n*Nat.clog 2 (max 1 n)+NativeGroupAndRouteNumericTags.work n ∧
      BEval (cap σ) program s cost d ∧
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
      d.mem (g+20)=s.mem (g+20) ∧ d.mem (g+22)=s.mem (g+22) ∧ d.mem (g+24)=s.mem (g+24) ∧
      ∀ j,128 ≤ j → (j < g ∨ arenaEnd g n ≤ j) → d.mem j=s.mem j) ∧ program.room
end DynApproxIdx.Main.NativePackedStableTagRouting


