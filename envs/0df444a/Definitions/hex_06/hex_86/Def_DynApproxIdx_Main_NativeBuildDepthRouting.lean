-- Prove2me | Definitions.hex_06.hex_86.Def_DynApproxIdx_Main_NativeBuildDepthRouting
-- name    : DynApproxIdx_Main_NativeBuildDepthRouting
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T17:46:41.980596+00:00
-- url     : https://prove2.me/theorems/068633c7-406a-5d7c-9dd5-d88d09fe74a1
-- title:
--   Build an errata depth routing tree from materialized tags
-- statement:
--   The fragment sorts catalog ranks by their tags, builds weighted buckets, and emits the physical routing tree while preserving the ordered ranks.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_b1.hex_27.Def_DynApproxIdx_Main_NativeDepthBucketBuild
import Definitions.hex_8c.hex_15.Def_DynApproxIdx_Main_NativeGroupAndRouteNumericTags

namespace DynApproxIdx.Main.NativeBuildDepthRouting
open RangeTree.RAM
open NativeRopePrefix (value)
open NativeMergeCatalog NativeNumericFormation
open NativeGroupAndRouteNumericTags (queueWords nodeWords apart)

def prepare := cmds [.set 40 (value 33),.set 41 (value 34),.set 42 (value 35)]
def program := Cmd.seq NativeSortNumericTags.program (.seq prepare NativeGroupAndRouteNumericTags.program)

structure Input (σ : ℕ) (m : Model) (src dst a out bucket queue node : ℕ) (tags ids : List ℕ) (s : NatState) : Prop where
  numeric : NativeDepthBucketBuild.Input m src dst a out bucket tags ids s
  capEq : m.R=cap σ
  room : m.g+36 < m.R
  queueWord : s.mem (m.g+34)=queue
  nodeWord : s.mem (m.g+35)=node
  held : ∀j∈([m.g+34,m.g+35]:List ℕ),m.held j ∧ outside src ids.length j ∧ outside dst ids.length j ∧ outside out ids.length j
  queueLow : 128 ≤ queue
  queueFit : queue+queueWords ids.length < m.R
  nodeLow : 128 ≤ node
  nodeFit : node+nodeWords ids.length < m.R
  bucketQueue : apart bucket (3*ids.length) queue (queueWords ids.length)
  bucketNode : apart bucket (3*ids.length) node (nodeWords ids.length)
  nodeQueue : apart node (nodeWords ids.length) queue (queueWords ids.length)
  sourceQueue : apart src ids.length queue (queueWords ids.length)
  otherQueue : apart dst ids.length queue (queueWords ids.length)
  sourceNode : apart src ids.length node (nodeWords ids.length)
  otherNode : apart dst ids.length node (nodeWords ids.length)

def Spec : Prop :=
  (∀ (σ : ℕ) (m : Model) (src dst a out bucket queue node : ℕ) (tags ids : List ℕ) (s : NatState),
    Input σ m src dst a out bucket queue node tags ids s →
    ∃ (cost base : ℕ) (d : NatState) (order : List ℕ),
      let keys:=NativeTagProjection.values tags order
      let bs:=NativeGroupNumericTags.buckets keys
      cost ≤ 11+NativeSortCatalog.Rate m ids.length*Nat.clog 2 (max 1 ids.length)+3*ids.length+
        NativeGroupAndRouteNumericTags.work ids.length ∧ BEval m.R program s cost d ∧
      (base=src ∨ base=dst) ∧ order.Perm ids ∧ wordsAt d.mem base order ∧
      NativeErrataBuckets.Good bs ∧ NativeErrataBuckets.tags bs=keys ∧
      wordsAt d.mem bucket (NativeErrataBuckets.records out bs) ∧
      wordsAt d.mem node (NativeErrataRouting.image node (NativeErrataRoutingBuild.target bs)) ∧ d.input=s.input ∧ d.output=s.output) ∧ program.room
end DynApproxIdx.Main.NativeBuildDepthRouting


