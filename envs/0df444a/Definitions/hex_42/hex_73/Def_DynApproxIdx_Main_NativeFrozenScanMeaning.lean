-- Prove2me | Definitions.hex_42.hex_73.Def_DynApproxIdx_Main_NativeFrozenScanMeaning
-- name    : DynApproxIdx_Main_NativeFrozenScanMeaning
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-11T01:41:15.349571+00:00
-- url     : https://prove2.me/theorems/42732005-c2ef-5b62-95c6-035e5fb9f0a3
-- title:
--   Identify the native frozen scan with the abstract live-anchor scan
-- statement:
--   The packed two-word records decode to exactly the live references of the original frozen block in original ordinal order.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_ca.hex_88.Def_DynApproxIdx_Main_NativeScanFrozenSource
import Definitions.hex_52.hex_fe.Def_DynApproxIdx_Main_FrozenAnchorCompaction

namespace DynApproxIdx.Main.NativeFrozenScanMeaning
open FrozenAnchorCoordinates FrozenAnchorCompaction FrozenAnchorBlocks
open NativeScanFrozenSource (records)

def survivors (node : Node) (rank : ℕ) (refs : List ℕ) : List (ℕ×ℕ) :=
  (refs.zipIdx rank).filterMap fun (ptr,i) =>
    let observed:=(readTree 0 i node).1
    if observed.2 then some (observed.1,ptr) else none

def words (xs : List (ℕ×ℕ)) := xs.flatMap fun (pos,ptr)=>[pos,ptr]

def Spec : Prop :=
  (∀ node rank refs,records node rank refs=words (survivors node rank refs)) ∧
  (∀ (b : Block) (node : Node) (refs : List ℕ) (decode : ℕ→Ref),
     b.positions=some node → refs.map decode=b.table.toList →
     (survivors node 0 refs).map (fun (pos,ptr)=>(pos,decode ptr))=(scan b).1)
end DynApproxIdx.Main.NativeFrozenScanMeaning


