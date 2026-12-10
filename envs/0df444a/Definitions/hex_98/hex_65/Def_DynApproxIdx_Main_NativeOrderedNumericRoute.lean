-- Prove2me | Definitions.hex_98.hex_65.Def_DynApproxIdx_Main_NativeOrderedNumericRoute
-- name    : DynApproxIdx_Main_NativeOrderedNumericRoute
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T17:53:59.214863+00:00
-- url     : https://prove2.me/theorems/986577c9-06d9-5992-87f2-4ce5ad5980f9
-- title:
--   Publish weighted routing with the selected rank bank
-- statement:
--   The numeric sorter, bucket constructor and routing tree preserve the actual selected rank-bank pointer in the arena header.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_06.hex_86.Def_DynApproxIdx_Main_NativeBuildDepthRouting
import Definitions.hex_a2.hex_41.Def_DynApproxIdx_Main_NativeSortNumericBank

namespace DynApproxIdx.Main.NativeOrderedNumericRoute
open RangeTree.RAM
open NativeMergeCatalog NativeNumericFormation
open NativeGroupAndRouteNumericTags (queueWords nodeWords)

def Spec : Prop :=
  (∀ (σ : ℕ) (m : Model) (src dst a out bucket queue node : ℕ) (tags ids : List ℕ) (s : NatState),
    NativeBuildDepthRouting.Input σ m src dst a out bucket queue node tags ids s →
    outside out ids.length (m.g+13) → outside bucket (3*ids.length) (m.g+13) →
    outside queue (queueWords ids.length) (m.g+13) → outside node (nodeWords ids.length) (m.g+13) →
    ∃ (cost base : ℕ) (d : NatState) (order : List ℕ),
      let keys:=NativeTagProjection.values tags order
      let bs:=NativeGroupNumericTags.buckets keys
      cost ≤ 11+NativeSortCatalog.Rate m ids.length*Nat.clog 2 (max 1 ids.length)+3*ids.length+
        NativeGroupAndRouteNumericTags.work ids.length ∧ BEval m.R NativeBuildDepthRouting.program s cost d ∧
      (base=src ∨ base=dst) ∧ d.mem (m.g+13)=base ∧ order.Perm ids ∧ wordsAt d.mem base order ∧
      NativeErrataBuckets.Good bs ∧ NativeErrataBuckets.tags bs=keys ∧
      wordsAt d.mem bucket (NativeErrataBuckets.records out bs) ∧
      wordsAt d.mem node (NativeErrataRouting.image node (NativeErrataRoutingBuild.target bs)) ∧ d.input=s.input ∧ d.output=s.output ∧
      ∀ j,m.held j → 128 ≤ j → ¬NativeCatalogSortPass.control m j →
        outside src ids.length j → outside dst ids.length j → outside out ids.length j →
        outside bucket (3*ids.length) j → outside queue (queueWords ids.length) j → outside node (nodeWords ids.length) j →
        d.mem j=s.mem j) ∧ NativeBuildDepthRouting.program.room
end DynApproxIdx.Main.NativeOrderedNumericRoute


