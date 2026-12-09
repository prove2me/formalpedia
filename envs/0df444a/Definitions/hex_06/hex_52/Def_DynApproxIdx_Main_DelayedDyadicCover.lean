-- Prove2me | Definitions.hex_06.hex_52.Def_DynApproxIdx_Main_DelayedDyadicCover
-- name    : DynApproxIdx_Main_DelayedDyadicCover
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-09T15:39:36.314121+00:00
-- url     : https://prove2.me/theorems/06527d5c-4e5a-59f4-9660-6742fd88f8f0
-- title:
--   Delayed dyadic query cover
-- statement:
--   After n insertions a computable list of at most three blocks per binary-logarithmic level and two recent entries partitions the whole insertion prefix. Every selected block has already seen two complete successor blocks. The schedule forwards arbitrary query results in exact insertion order. During catch-up a fresh deletion takes effect immediately and each new insertion discharges one pending deletion. The construction emits at most one valid physical deletion per event, and its physical live set is exactly current when the pending budget is exhausted.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Section 8, fully dynamic errata trees via deletion-only blocks.

import Mathlib

namespace DynApproxIdx.Main.DelayedDyadic

/-- After n insertions, the number of blocks of length 2^level that have had
two complete successor blocks to build and to catch up with deletions. -/
def ready (n level : ℕ) := n / 2^level - 2

/-- Each pair is a block level and its zero-based index at that level. -/
abbrev Block := ℕ × ℕ
def entries (b : Block) := List.range' (b.2*2^b.1) (2^b.1)

/-- The complete blocks newly needed when refining a cover by one level. -/
def row (n level : ℕ) : List Block :=
  let start := 2*ready n (level+1)
  (List.range' start (ready n level - start)).map fun j => (level,j)

/-- Query coarser blocks first and fill the uncovered suffix at each finer level. -/
def levels (n level : ℕ) : ℕ → List Block
  | 0 => []
  | d+1 => levels n (level+1) d ++ row n level

def blocks (n : ℕ) := levels n 0 (Nat.log 2 n + 1)
def recent (n : ℕ) := List.range' (ready n 0) (n - ready n 0)

end DynApproxIdx.Main.DelayedDyadic


