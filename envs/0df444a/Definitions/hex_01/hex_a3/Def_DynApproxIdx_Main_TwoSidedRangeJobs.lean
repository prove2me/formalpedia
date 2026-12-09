-- Prove2me | Definitions.hex_01.hex_a3.Def_DynApproxIdx_Main_TwoSidedRangeJobs
-- name    : DynApproxIdx_Main_TwoSidedRangeJobs
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-09T16:50:21.308709+00:00
-- url     : https://prove2.me/theorems/01a34fac-2f30-5757-bb86-fba5cd4f44d0
-- title:
--   Enumerated rectangle jobs across error-budget planes
-- statement:
--   The actual rectangle job list enumerates exactly all pairs of one-sided windows on every complementary error-budget plane, for edit or Hamming queries. Its length, counted with multiplicity and multiplied by k!, is at most 216^k L^k whenever L bounds k and both binary dictionary ranks.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Section 8.1 and Corollary 6.10, two-sided nesting query time.

import Definitions.hex_57.hex_35.Def_DynApproxIdx_Main_NestingSubstitutionRectangles
import Definitions.hex_6e.hex_89.Def_DynApproxIdx_Main_ErrataQueryWork
namespace DynApproxIdx.Main.TwoSidedRangeJobs
open ErrataDivergence ErrataBuckets TerminalPairs SubstitutionCoordinates IndexedErrata NestingEdits

def axis (mode : Bool) := if mode then windowsH else windows

/-- All range-reporting calls, each tagged with the budget plane it queries. -/
def rectangles (mode : Bool) (k m : ℕ) (p q : Word) (xs ys : List Entry) :
    List (ℕ × Window × Window) :=
  (List.range (k+1)).flatMap fun i =>
    (axis mode i m xs p).flatMap fun a => (axis mode (k-i) m ys q).map (fun b => (i,a,b))
end DynApproxIdx.Main.TwoSidedRangeJobs


