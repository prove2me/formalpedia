-- Prove2me | Definitions.hex_84.hex_55.Def_DynApproxIdx_Main_NativeErrataTransformBuckets
-- name    : DynApproxIdx_Main_NativeErrataTransformBuckets
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T20:35:48.676076+00:00
-- url     : https://prove2.me/theorems/8455cf8e-9e9b-5d21-a9ee-5ab0f86b36f6
-- title:
--   Share one transformed copy of each bucket across all routing handles
-- statement:
--   Pointwise errata copies or tails commute exactly with ordered grouping. A handle can select the already materialized rows of its buckets even when some transformed buckets are empty.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_16.hex_ef.Def_DynApproxIdx_Main_NativeErrataHandleContents

namespace DynApproxIdx.Main.NativeErrataTransformBuckets
open ErrataDivergence (Word)
open ErrataBuckets (Bucket weights contentsOf grouped)
open BatchedErrata (transform)
open WeightedGroups (Item)
open NativeErrataPayloadRanks (extent)

def rows (f : Word→List Word) (bs : List Bucket) : List Bucket :=
  bs.map fun (key,catalog)=>(key,transform f catalog)

def Spec : Prop :=
  ∀ (f : Word→List Word) (bs : List Bucket),
    (∀ key,contentsOf (rows f bs) key=transform f (contentsOf bs key)) ∧
    (∀ (pieces : List Item),grouped (rows f bs) pieces=transform f (grouped bs pieces)) ∧
    extent (rows f bs)=transform f (extent bs) ∧
    ((weights (rows f bs)).map Prod.fst)=(weights bs).map Prod.fst
end DynApproxIdx.Main.NativeErrataTransformBuckets


