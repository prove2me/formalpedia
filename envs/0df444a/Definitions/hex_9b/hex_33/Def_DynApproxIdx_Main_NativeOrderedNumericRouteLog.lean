-- Prove2me | Definitions.hex_9b.hex_33.Def_DynApproxIdx_Main_NativeOrderedNumericRouteLog
-- name    : DynApproxIdx_Main_NativeOrderedNumericRouteLog
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T18:35:48.031809+00:00
-- url     : https://prove2.me/theorems/9b33f381-5962-50c8-a5c2-3c1a9116a8cf
-- title:
--   Retain both the selected rank bank and the traversal records of numeric routing
-- statement:
--   The whole sorting, grouping, and weighted-routing fragment keeps the rank-bank pointer and the complete physical task records for later catalog construction.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_06.hex_86.Def_DynApproxIdx_Main_NativeBuildDepthRouting
import Definitions.hex_a2.hex_41.Def_DynApproxIdx_Main_NativeSortNumericBank
import Definitions.hex_63.hex_4d.Def_DynApproxIdx_Main_NativeGroupWithRoutingLog

namespace DynApproxIdx.Main.NativeOrderedNumericRouteLog
open RangeTree.RAM
open NativeMergeCatalog NativeNumericFormation
open NativeGroupAndRouteNumericTags (queueWords nodeWords)

def Spec : Prop :=
  (∀ (σ : ℕ) (m : Model) (src dst a out bucket queue node : ℕ) (tags ids : List ℕ) (s : NatState),
    NativeBuildDepthRouting.Input σ m src dst a out bucket queue node tags ids s →
    outside out ids.length (m.g+13) → outside bucket (3*ids.length) (m.g+13) →
    outside queue (queueWords ids.length) (m.g+13) → outside node (nodeWords ids.length) (m.g+13) →
    ∃ (cost base : ℕ) (d : NatState) (order : List ℕ) (trace : List NativeErrataRoutingBuild.Job),
      let keys:=NativeTagProjection.values tags order
      let bs:=NativeGroupNumericTags.buckets keys
      cost ≤ 11+NativeSortCatalog.Rate m ids.length*Nat.clog 2 (max 1 ids.length)+3*ids.length+
        NativeGroupAndRouteNumericTags.work ids.length ∧ BEval m.R NativeBuildDepthRouting.program s cost d ∧
      (base=src ∨ base=dst) ∧ d.mem (m.g+13)=base ∧ order.Perm ids ∧ wordsAt d.mem base order ∧
      NativeErrataBuckets.Good bs ∧ NativeErrataBuckets.tags bs=keys ∧
      wordsAt d.mem bucket (NativeErrataBuckets.records out bs) ∧
      wordsAt d.mem node (NativeErrataRouting.image node (NativeErrataRoutingBuild.target bs)) ∧
      NativeErrataRoutingLog.Visits out bs [(NativeErrataRoutingBuild.rootTask bs node,NativeErrataRoutingBuild.target bs)] trace ∧
      trace.length=2*bs.length+1 ∧
      trace.Perm (NativeErrataRoutingLog.jobs (NativeErrataRoutingBuild.rootTask bs node) (NativeErrataRoutingBuild.target bs)) ∧
      wordsAt d.mem queue (NativeErrataRoutingBuild.data trace) ∧ (∀j∈trace,NativeErrataRoutingShape.Shape out bs j.1 j.2) ∧
      d.input=s.input ∧ d.output=s.output ∧
      ∀ j,m.held j → 128 ≤ j → ¬NativeCatalogSortPass.control m j →
        outside src ids.length j → outside dst ids.length j → outside out ids.length j →
        outside bucket (3*ids.length) j → outside queue (queueWords ids.length) j → outside node (nodeWords ids.length) j →
        d.mem j=s.mem j) ∧ NativeBuildDepthRouting.program.room
end DynApproxIdx.Main.NativeOrderedNumericRouteLog


