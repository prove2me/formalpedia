-- Prove2me | Definitions.hex_27.hex_c7.Def_DynApproxIdx_Main_NativeErrataPayloadRanks
-- name    : DynApproxIdx_Main_NativeErrataPayloadRanks
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T20:32:36.617281+00:00
-- url     : https://prove2.me/theorems/27c79265-0174-5ff6-a64d-25079dbb6836
-- title:
--   Identify the exact catalog payload of a weighted range of buckets
-- statement:
--   Weighted grouping depends only on the tag array, and a consecutive bucket range is exactly its contiguous interval of catalog entries.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_5a.hex_1e.Def_DynApproxIdx_Main_NativeGroupNumericTags
import Definitions.hex_2f.hex_bd.Def_DynApproxIdx_Main_NativeErrataSubtreeRanks
import Definitions.hex_e3.hex_ff.Def_DynApproxIdx_Main_BatchedErrataSearch

namespace DynApproxIdx.Main.NativeErrataPayloadRanks
open ErrataBuckets (Entry Bucket gather weights)
open WeightedGroups (mass)

def extent (bs : List Bucket) := bs.flatMap Prod.snd

def Spec : Prop :=
  (∀ (tag : Entry→ℕ) (xs : List Entry),weights (gather tag xs)=NativeGroupNumericTags.buckets (xs.map tag) ∧
    extent (gather tag xs)=xs) ∧
  ∀ (bs : List Bucket) (lo width : ℕ),
    NativeErrataBuckets.Good (weights bs) → lo+width ≤ bs.length →
    let part:=((weights bs).drop lo).take width
    let shift:=mass ((weights bs).take lo)
    let size:=mass ((weights bs).take (lo+width))-shift
    ErrataBuckets.grouped bs part=((extent bs).drop shift).take size
end DynApproxIdx.Main.NativeErrataPayloadRanks


