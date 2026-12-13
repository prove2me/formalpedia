-- Prove2me | Definitions.hex_31.hex_93.Def_DynApproxIdx_Main_NativeEditLengthSupport
-- name    : DynApproxIdx_Main_NativeEditLengthSupport
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-13T15:01:04.476681+00:00
-- url     : https://prove2.me/theorems/319310e3-2de7-5eff-9d94-689a83460926
-- title:
--   Alignment paths and their length potential
-- statement:
--   These auxiliary paths make explicit a shortest alignment from the origin to any pair of string lengths. The potential is the pattern-coordinate advance minus the text-coordinate advance, while pathCost sums the alignment-edge costs. They support a formal proof that edit distance is at least the difference in string lengths.
-- source:
--   Definitions of IsStep, IsAlignment, stepCost, and alnCost in PMEdits_Main_Strings.

import Definitions.hex_ea.hex_a6.Def_PMEdits_Main_Strings

namespace DynApproxIdx.Main.NativeEditLengthSupport
open PMEdits.Main

/-- The progress in the pattern coordinate minus the text coordinate along an alignment path. -/
def potential (u : ℤ × ℤ) : ℤ := u.1 - u.2

/-- Total alignment cost accumulated edge by edge along the displayed path. -/
def pathCost (X Y : ℤ → ℕ) : List (ℤ × ℤ) → ℕ
  | u :: v :: xs => stepCost X Y u v + pathCost X Y (v :: xs)
  | _ => 0

/-- A vertical alignment path from `(0,0)` to `(0,n)`. -/
def verticalPath : ℕ → List (ℤ × ℤ)
  | 0 => [(0,0)]
  | n+1 => (0,0) :: (verticalPath n).map (fun p => (p.1, p.2+1))

/-- An alignment path from `(0,0)` to `(m,n)`, first advancing in the pattern coordinate and
then in the text coordinate. -/
def alignmentPath : ℕ → ℕ → List (ℤ × ℤ)
  | 0, n => verticalPath n
  | m+1, n => (0,0) :: (alignmentPath m n).map (fun p => (p.1+1, p.2))

end DynApproxIdx.Main.NativeEditLengthSupport


