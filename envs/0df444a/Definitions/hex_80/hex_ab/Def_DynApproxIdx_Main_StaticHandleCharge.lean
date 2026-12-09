-- Prove2me | Definitions.hex_80.hex_ab.Def_DynApproxIdx_Main_StaticHandleCharge
-- name    : DynApproxIdx_Main_StaticHandleCharge
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-09T16:46:13.609099+00:00
-- url     : https://prove2.me/theorems/80abbb57-8328-56ee-917c-027911c0e427
-- title:
--   Ownership multiplicities, memory charges and recursive bucket reserves
-- statement:
--   For arbitrary per-bucket ownership multiplicities and a monotone storage bound by rank, all precomputed subtree and singleton handles together cost at most twice the root rank reserve per owned entry. Lower-rank storage credit is retained for every individual bucket, and the bound permits each key to produce three corrected variants.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Section 8, Fact 8.2, construction and space of the static index.

import Definitions.hex_7a.hex_0d.Def_DynApproxIdx_Main_ErrataRankCharge
namespace DynApproxIdx.Main.StaticHandleCharge
open WeightedGroups GroupRouting StaticCatalogs ErrataRankCharge

/-- Count a chosen identifier with multiplicity across a list of weighted buckets. -/
def owned (C : Item → ℕ) (xs : List Item) := (xs.map C).sum

/-- Cost of all stored handles for the chosen identifier, permitting dictionary tripling. -/
def handleCost (C : Item → ℕ) (F : ℕ → ℕ) (p : Piece) :=
  owned C (members p)*F (rank (3*mass (members p)))

/-- Rank credit left for recursively indexing each exact bucket. -/
def credits (C : Item → ℕ) (G : ℕ → ℕ) (xs : List Item) :=
  (xs.map fun a => C a * reserve G (rank a.2)).sum
end DynApproxIdx.Main.StaticHandleCharge


