-- Prove2me | Definitions.hex_16.hex_ef.Def_DynApproxIdx_Main_NativeErrataHandleContents
-- name    : DynApproxIdx_Main_NativeErrataHandleContents
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T20:34:10.62945+00:00
-- url     : https://prove2.me/theorems/16ef96b4-480d-5ffc-804a-1dfe151f7421
-- title:
--   Identify exact payloads for all loaded routing handles
-- statement:
--   The rank windows loaded for subtrees and singleton pivots select precisely their abstract catalog payloads, including empty subtrees.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_27.hex_c7.Def_DynApproxIdx_Main_NativeErrataPayloadRanks

namespace DynApproxIdx.Main.NativeErrataHandleContents
open ErrataBuckets (Bucket weights contentsOf grouped)
open NativeErrataSubtreeRanks (offset width)
open NativeErrataPayloadRanks (extent)
open NativeErrataRoutingNode (Task)
open NativeErrataRoutingShape (Shape AtRank)
open WeightedGroups (Tree mass contents)

def Spec : Prop :=
  (∀ (bs : List Bucket) (start : ℕ) (t : Task) (tree : Tree),NativeErrataBuckets.Good (weights bs) →
    Shape start (weights bs) t tree →
    grouped bs (contents tree)=((extent bs).drop (offset (weights bs) t)).take (width (weights bs) t)) ∧
  ∀ (bs : List Bucket) (start : ℕ) (t : Task) (i : ℕ),NativeErrataBuckets.Good (weights bs) →
    t.low+t.count ≤ (weights bs).length → AtRank start (weights bs) t i →
    let item:=(weights bs)[i]!
    contentsOf bs item.1=((extent bs).drop (mass ((weights bs).take i))).take item.2
end DynApproxIdx.Main.NativeErrataHandleContents


