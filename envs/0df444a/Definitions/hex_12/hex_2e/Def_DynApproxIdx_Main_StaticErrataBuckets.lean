-- Prove2me | Definitions.hex_12.hex_2e.Def_DynApproxIdx_Main_StaticErrataBuckets
-- name    : DynApproxIdx_Main_StaticErrataBuckets
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-09T16:02:24.231556+00:00
-- url     : https://prove2.me/theorems/122e179a-b8e0-5348-878d-3f42acb95921
-- title:
--   Static grouping pass and weighted index over dictionary entries
-- statement:
--   Sort any multiset of labeled words by a natural-valued group key, gather each equal-key run in one pass, and build the weighted comparison hierarchy on the resulting buckets. A search returns lower, equal and upper bucket groups that reconstruct a permutation of the exact input and obey their specified inequalities. The number of group handles is at most twice the number of comparisons. The comparison bound reflects the population of the equal bucket, and remains logarithmic even when that bucket is empty.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Section 8, Fact 8.2, weighted group dictionaries for reference-path errata queries.

import Definitions.hex_57.hex_d5.Def_DynApproxIdx_Main_ErrataDivergence
import Definitions.hex_9d.hex_41.Def_DynApproxIdx_Main_ErrataGroupRouting
import Definitions.hex_7c.hex_aa.Def_DynApproxIdx_Main_MajorityReference

namespace DynApproxIdx.Main.ErrataBuckets
open ErrataDivergence WeightedGroups GroupRouting

abbrev Entry := ℕ × Word
abbrev Bucket := ℕ × List Entry

/-- Linear grouping pass after sorting by the static key. -/
def gather (tag : Entry → ℕ) : List Entry → List Bucket
  | [] => []
  | x::xs => match gather tag xs with
    | [] => [(tag x,[x])]
    | (k,ys)::bs => if tag x=k then (k,x::ys)::bs else (tag x,[x])::(k,ys)::bs

def bins (tag : Entry → ℕ) (xs : List Entry) :=
  gather tag (xs.mergeSort (fun a b => tag a ≤ tag b))

def weights (bs : List Bucket) : List Item := bs.map fun b => (b.1,b.2.length)

def contentsOf (bs : List Bucket) (key : ℕ) : List Entry :=
  (bs.lookup key).getD []

def grouped (bs : List Bucket) (is : List Item) := is.flatMap fun i => contentsOf bs i.1

def splitAt (bs : List Bucket) (q : ℕ) : Route :=
  route q (build (Nat.log 2 (mass (weights bs))+1) (weights bs))
end DynApproxIdx.Main.ErrataBuckets


