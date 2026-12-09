-- Prove2me | Definitions.hex_f2.hex_2d.Def_DynApproxIdx_Main_ErrataRankBudget
-- name    : DynApproxIdx_Main_ErrataRankBudget
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-09T16:33:22.333812+00:00
-- url     : https://prove2.me/theorems/f22dea93-634b-537d-8300-04054a0c9b47
-- title:
--   Per-rank search recurrence with fixed polynomial local work
-- statement:
--   Assume at most A lower-budget jobs per rank up to j+s in a collapsed traversal, and nonrecursive polynomial work in the starting rank. Prove an explicit binomial envelope and an integer factorial bound for every k and j bounded by L. The exponent of the polynomial local overhead is independent of the edit budget.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Section 8, Fact 8.2, weighted recursive search complexity.

import Mathlib
namespace DynApproxIdx.Main.ErrataRankBudget

/-- Nodes with remaining edit budget k may issue calls at the next lower
budget. At most A calls are charged to each rank i ≤ j+s, with j the
current rank. Charge the nonrecursive work once per collapsed traversal. -/
def RankedWork (T : ℕ → ℕ → ℕ) (A s B e : ℕ) : Prop :=
  (∀ j, T 0 j ≤ B*(j+1)^e) ∧
  ∀ k j, T (k+1) j ≤ B*(j+1)^e + A*(∑ i ∈ Finset.range (j+s+1), T k i)

end DynApproxIdx.Main.ErrataRankBudget


