-- Prove2me | Definitions.hex_63.hex_4d.Def_DynApproxIdx_Main_NativeGroupWithRoutingLog
-- name    : DynApproxIdx_Main_NativeGroupWithRoutingLog
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T18:32:49.805492+00:00
-- url     : https://prove2.me/theorems/634da1a6-67c8-541f-b60e-aee53872c565
-- title:
--   Build weighted buckets and retain the physical routing task list
-- statement:
--   The combined numeric scan and tree constructor keeps the physical task records for every routing subtree, as well as the weighted bucket and node data.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_8c.hex_15.Def_DynApproxIdx_Main_NativeGroupAndRouteNumericTags
import Definitions.hex_a5.hex_67.Def_DynApproxIdx_Main_NativeErrataRoutingLog

namespace DynApproxIdx.Main.NativeGroupWithRoutingLog
open RangeTree.RAM
open NativeNumericFormation (wordsAt)
open NativeGroupAndRouteNumericTags (work bucketWords queueWords nodeWords)

def Spec : Prop :=
  (∀ (σ g src dst queue node : ℕ) (xs : List ℕ) (s : NatState),
    xs.Pairwise (· ≤ ·) → NativeGroupAndRouteNumericTags.Input σ g src dst queue node xs s →
    let bs:=NativeGroupNumericTags.buckets xs
    ∃ (cost : ℕ) (d : NatState) (trace : List NativeErrataRoutingBuild.Job),cost ≤ work xs.length ∧ BEval (cap σ) NativeGroupAndRouteNumericTags.program s cost d ∧
      NativeErrataBuckets.Good bs ∧ NativeErrataBuckets.tags bs=xs ∧
      wordsAt d.mem dst (NativeErrataBuckets.records src bs) ∧
      wordsAt d.mem node (NativeErrataRouting.image node (NativeErrataRoutingBuild.target bs)) ∧
      NativeErrataRoutingLog.Visits src bs [(NativeErrataRoutingBuild.rootTask bs node,NativeErrataRoutingBuild.target bs)] trace ∧
      trace.length=2*bs.length+1 ∧
      trace.Perm (NativeErrataRoutingLog.jobs (NativeErrataRoutingBuild.rootTask bs node) (NativeErrataRoutingBuild.target bs)) ∧
      wordsAt d.mem queue (NativeErrataRoutingBuild.data trace) ∧
      (∀ j∈trace,NativeErrataRoutingShape.Shape src bs j.1 j.2) ∧
      d.input=s.input ∧ d.output=s.output ∧
      ∀j,128 ≤ j → (j < dst ∨ dst+bucketWords xs.length ≤ j) →
        (j < queue ∨ queue+queueWords xs.length ≤ j) → (j < node ∨ node+nodeWords xs.length ≤ j) → d.mem j=s.mem j) ∧
  NativeGroupAndRouteNumericTags.program.room
end DynApproxIdx.Main.NativeGroupWithRoutingLog


