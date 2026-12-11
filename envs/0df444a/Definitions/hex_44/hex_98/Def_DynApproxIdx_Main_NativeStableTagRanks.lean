-- Prove2me | Definitions.hex_44.hex_98.Def_DynApproxIdx_Main_NativeStableTagRanks
-- name    : DynApproxIdx_Main_NativeStableTagRanks
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T20:34:01.745073+00:00
-- url     : https://prove2.me/theorems/449803bd-6240-5ad0-bb57-e22bd7153c4e
-- title:
--   Identify the exact stable numeric rank order and its abstract errata bins
-- statement:
--   The dense numeric rank sort projects to the same entry list as the abstract stable tag sort and produces exactly the abstract bucket weights.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_27.hex_c7.Def_DynApproxIdx_Main_NativeErrataPayloadRanks

namespace DynApproxIdx.Main.NativeStableTagRanks
open ErrataBuckets (Entry)
open NativeTagProjection (values)

def rankOrder (ts : List ℕ) :=
  (List.range ts.length).mergeSort fun a b=>decide (ts[a%ts.length]! ≤ ts[b%ts.length]!)

def Spec : Prop :=
  ∀ (tag : Entry→ℕ) (xs : List Entry),
    let ts:=xs.map tag
    let ids:=rankOrder ts
    let ys:=xs.mergeSort (fun a b=>decide (tag a ≤ tag b))
    ids.map (fun i=>xs[i]!)=ys ∧
    values ts ids=ys.map tag ∧
    NativeGroupNumericTags.buckets (values ts ids)=ErrataBuckets.weights (ErrataBuckets.bins tag xs)
end DynApproxIdx.Main.NativeStableTagRanks


