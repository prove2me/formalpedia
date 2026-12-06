-- Prove2me | Definitions.hex_d6.hex_39.Def_SscModeEnumeration
-- name    : SscModeEnumeration
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:52:52.868049+00:00
-- url     : https://prove2.me/theorems/d6392c55-5a17-5a7d-be25-4cbd73ca7f5f
-- title:
--   Depth-first traversal of the weighted mode budget
-- statement:
--   Positive mode weights are represented as successors. The executable traversal calls its consumer at a leaf and stores the current prefix in reverse order.

import Mathlib.Data.List.Nodup
import Mathlib.Algebra.BigOperators.Ring.List

namespace Ssc.D1

/-- A tier indexed from zero contributes its successor as the mode weight. -/
def exponentCost (tiers exponents : List ℕ) : ℕ :=
  (tiers.zipWith (fun j x => (j+1)*x) exponents).sum

/-- The specification of the ordered enumeration at an inclusive budget. -/
def exponentLists : List ℕ → ℕ → List (List ℕ)
  | [], _ => [[]]
  | j :: rest, budget =>
    (List.range (budget/(j+1)+1)).flatMap (fun x =>
      (exponentLists rest (budget-(j+1)*x)).map (x :: ·))

/-- Depth-first traversal. The callback receives one complete tuple and its accumulator.
The explicit prefix is stored in reverse order until a leaf is reached. -/
def visitExponents {σ : Type} (emit : σ → List ℕ → σ) :
    List ℕ → ℕ → List ℕ → σ → σ
  | [], _, revPath, acc => emit acc revPath.reverse
  | j :: rest, budget, revPath, acc =>
    (List.range (budget/(j+1)+1)).foldl (fun a x =>
      visitExponents emit rest (budget-(j+1)*x) (x::revPath) a) acc

/-- Number of feasible prefixes in this recursion tree, including the empty one. -/
def prefixCount : List ℕ → ℕ → ℕ
  | [], _ => 1
  | j :: rest, budget => 1+((List.range (budget/(j+1)+1)).map
      (fun x => prefixCount rest (budget-(j+1)*x))).sum

end Ssc.D1


