-- Prove2me | Definitions.hex_7a.hex_0d.Def_DynApproxIdx_Main_ErrataRankCharge
-- name    : DynApproxIdx_Main_ErrataRankCharge
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-09T16:38:04.646262+00:00
-- url     : https://prove2.me/theorems/7a0d04d6-d6d8-50cc-a528-5479f8c88f7a
-- title:
--   Rank reserves for recursively corrected dictionaries
-- statement:
--   For any monotone work bound on dictionary rank, sum the charges of the actual lower and upper payloads, allowing every payload to triple in size. After reserving all ranks strictly below the continuing equal bucket, the sum is bounded by two copies of the initial rank reserve, with a two-rank allowance for edits.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Section 8, Fact 8.2, accounting for the weighted search and corrected keys.

import Definitions.hex_02.hex_07.Def_DynApproxIdx_Main_WeightedPayloadTrace

namespace DynApproxIdx.Main.ErrataRankCharge
open ErrataBuckets
def rank (n : ℕ) := Nat.log 2 n

/-- Prefix sum of the allowed work at ranks strictly below t. -/
def reserve (F : ℕ → ℕ) (t : ℕ) := ∑ i ∈ Finset.range t, F i

/-- Charge a payload enough to handle any of the at most three corrected keys
generated for one dictionary entry. -/
def charge (F : ℕ → ℕ) (db : List Entry) := F (rank (3*db.length))
end DynApproxIdx.Main.ErrataRankCharge


