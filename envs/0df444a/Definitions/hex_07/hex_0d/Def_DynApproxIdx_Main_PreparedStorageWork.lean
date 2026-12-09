-- Prove2me | Definitions.hex_07.hex_0d.Def_DynApproxIdx_Main_PreparedStorageWork
-- name    : DynApproxIdx_Main_PreparedStorageWork
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-09T16:54:11.17908+00:00
-- url     : https://prove2.me/theorems/070d9ea6-74ab-5b26-9100-447e167e9596
-- title:
--   Rank budgets for offline dictionary copies
-- statement:
--   In every actual precomputed dictionary family, unchanged-budget children preserve at most the initial identifier multiplicity. For every positive monotone lower-budget storage bound, the direct and recursive dictionary charges together with all unchanged-budget child reserves fit in 24 copies of the original rank reserve per original identifier occurrence.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Section 8, Fact 8.2, construction and space.

import Definitions.hex_58.hex_d7.Def_DynApproxIdx_Main_PreparedLightChildren
namespace DynApproxIdx.Main.PreparedStorageWork
open ErrataRankCharge StaticBucketStorage ErrataBuckets
def prior (F : ℕ → ℕ) (xs : List Entry) := reserve (fun j => F (j+2)) (rank xs.length)
def inclusive (F : ℕ → ℕ) (xs : List Entry) := reserve (fun j => F (j+2)) (rank xs.length+1)
def billed (F : ℕ → ℕ) (xs : List Entry) := F (rank (3*xs.length))
end DynApproxIdx.Main.PreparedStorageWork


