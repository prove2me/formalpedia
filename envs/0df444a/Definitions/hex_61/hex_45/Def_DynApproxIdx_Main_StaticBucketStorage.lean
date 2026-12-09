-- Prove2me | Definitions.hex_61.hex_45.Def_DynApproxIdx_Main_StaticBucketStorage
-- name    : DynApproxIdx_Main_StaticBucketStorage
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-09T16:47:56.60466+00:00
-- url     : https://prove2.me/theorems/6145c630-6b7d-5a93-a56c-2c66f2e349d5
-- title:
--   Storage charges for physical identifier copies in static errata dictionaries
-- statement:
--   The physically enumerable lists of weighted-group dictionaries charge at most two rank reserves per original occurrence of an identifier, while retaining the lower-rank reserve of every exact bucket. The estimate holds for repeated keys, repeated IDs and every monotone rank-dependent cost, with room for three edited variants of each entry.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Section 8, Fact 8.2, index construction and space.

import Definitions.hex_80.hex_ab.Def_DynApproxIdx_Main_StaticHandleCharge

namespace DynApproxIdx.Main.StaticBucketStorage
open ErrataBuckets ErrataRankCharge

/-- Number of physical entries labelled with the given identifier. -/
def copiesOf (id : ℕ) (xs : List Entry) :=
  xs.countP fun e => decide (e.1=id)

/-- Sum storage charges for all physical copies of one identifier. -/
def storage (id : ℕ) (f : List Entry → ℕ) (dbs : List (List Entry)) :=
  (dbs.map (fun xs => copiesOf id xs*f xs)).sum
end DynApproxIdx.Main.StaticBucketStorage


