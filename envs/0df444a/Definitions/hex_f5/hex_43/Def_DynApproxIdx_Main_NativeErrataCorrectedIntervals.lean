-- Prove2me | Definitions.hex_f5.hex_43.Def_DynApproxIdx_Main_NativeErrataCorrectedIntervals
-- name    : DynApproxIdx_Main_NativeErrataCorrectedIntervals
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T20:37:20.52965+00:00
-- url     : https://prove2.me/theorems/f5439d9c-0736-5868-83be-68d00050a8a0
-- title:
--   Match compact corrected ranges to the transformed original handles
-- statement:
--   The weights of the transformed buckets give the correct output rank interval, even when individual buckets become empty.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_84.hex_55.Def_DynApproxIdx_Main_NativeErrataTransformBuckets

namespace DynApproxIdx.Main.NativeErrataCorrectedIntervals
open ErrataDivergence (Word)
open ErrataBuckets (Bucket weights grouped)
open BatchedErrata (transform)
open NativeErrataPayloadRanks (extent)
open NativeErrataTransformBuckets (rows)
open WeightedGroups (mass)

def Spec : Prop :=
  ∀ (f : Word→List Word) (bs : List Bucket) (lo len : ℕ),
    NativeErrataBuckets.Good (weights bs) → lo+len ≤ bs.length →
    let tags:=((weights bs).drop lo).take len
    let corrected:=rows f bs
    let w:=weights corrected
    let shift:=mass (w.take lo)
    let size:=mass (w.take (lo+len))-shift
    transform f (grouped bs tags)=((extent corrected).drop shift).take size
end DynApproxIdx.Main.NativeErrataCorrectedIntervals


