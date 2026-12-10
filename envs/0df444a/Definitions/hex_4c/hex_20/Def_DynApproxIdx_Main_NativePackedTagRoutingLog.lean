-- Prove2me | Definitions.hex_4c.hex_20.Def_DynApproxIdx_Main_NativePackedTagRoutingLog
-- name    : DynApproxIdx_Main_NativePackedTagRoutingLog
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T18:38:13.817061+00:00
-- url     : https://prove2.me/theorems/4c202925-b0db-5b0c-bc76-62fc829b6aa3
-- title:
--   Build packed numeric routing with its complete task log
-- statement:
--   The packed pipeline creates its header and sorted rank bank, builds the weighted routing image, then exposes the physical traversal records and retained majority data.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_f2.hex_53.Def_DynApproxIdx_Main_NativePackedRoutingHeader
import Definitions.hex_9b.hex_33.Def_DynApproxIdx_Main_NativeOrderedNumericRouteLog

namespace DynApproxIdx.Main.NativePackedTagRoutingLog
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
      (base=ranks g n ∨ base=other g n) ∧ d.mem (g+13)=base ∧ order.Perm (List.range n) ∧ wordsAt d.mem base order ∧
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
end DynApproxIdx.Main.NativePackedTagRoutingLog


