-- Prove2me | Definitions.hex_72.hex_10.Def_DynApproxIdx_Main_TwoSidedPointStorage
-- name    : DynApproxIdx_Main_TwoSidedPointStorage
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-09T16:59:37.00394+00:00
-- url     : https://prove2.me/theorems/72106d45-8304-5cad-adef-37b67e6cc5dc
-- title:
--   Plane-indexed physical point identifiers removed by one deletion
-- statement:
--   With unique original IDs, a deletion erases at most (392 L)^k/k! physical point rows over all budget planes. All point sets together contain at most that many points per original ID. This is proved for the actual physically enumerated deletion lists and concrete Hamming or edit point sets.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Section 8.1 and Corollary 6.10, space and deletion-only updates.

import Definitions.hex_04.hex_3b.Def_DynApproxIdx_Main_StaticCatalogWork
import Definitions.hex_01.hex_a3.Def_DynApproxIdx_Main_TwoSidedRangeJobs
namespace DynApproxIdx.Main.TwoSidedPointStorage
open NestingEdits NestingSubstitutions TerminalPairs IndexedErrata SubstitutionCoordinates
def planeFor (mode : Bool) := if mode then planeH else plane
def coordinateList (mode : Bool) := if mode then coordsH else coords

/-- Frozen physical point indices to erase when a logical item is deleted.
The first coordinate selects its error-budget plane. -/
def erasures (mode : Bool) (ids : List ℕ) (left right : ℕ → List ℕ) (m k id : ℕ) :=
  (List.range (k+1)).flatMap fun i =>
    (copyIndices (planeFor mode ids left right m k i) id).map fun j => (i,j)
end DynApproxIdx.Main.TwoSidedPointStorage


