-- Prove2me | Definitions.hex_b2.hex_f2.Def_DynStrings_Supplement_FusionHeapQueries
-- name    : DynStrings_Supplement_FusionHeapQueries
-- status  : Definition
-- author  : @ajhconway
-- created : 2026-12-04T00:06:24.443236+00:00
-- url     : https://prove2.me/theorems/b2f2da14-0f4e-55fb-92ba-c74a177e6dda
-- title:
--   Heap header and query routines for a fusion node
-- statement:
--   An eighteen-cell node header carries words for bit projection and wildcard matching, as well as a pointer to the full key array. The two queries read those fields from the heap with a fixed sequence of Word-RAM instructions.
-- source:
--   Pătraşcu and Thorup, Dynamic Integer Sets with Optimal Rank, Select, and Predecessor Search, Sections 2 and 3. https://arxiv.org/abs/1408.3045. Dictionary toolkit of Optimal Dynamic Strings in Compressed Space, Appendix A.2.

import Definitions.hex_9c.hex_4a.Def_DynStrings_Supplement_FusionLookup

namespace DynStrings.Supplement.FusionFields

open scoped BigOperators

def matchStages : List Program := [projectKey, loadMatchRows, matchRows]

end DynStrings.Supplement.FusionFields

namespace DynStrings.Supplement.FusionFields

open scoped BigOperators

/-- Copy a heap cell into a register. The pointer lives in register
eight and the index is temporarily held in register nine. -/
def loadHeaderCell (dst source : ℕ) : Program :=
  [.const 9 source, .load dst 8 9, .halt]

def loadHeaderCells (dst source : ℕ) : ℕ → List Program
  | 0 => []
  | n + 1 => loadHeaderCell dst source :: loadHeaderCells (dst + 1) (source + 1) n

end DynStrings.Supplement.FusionFields

namespace DynStrings.Supplement.FusionFields

open scoped BigOperators

/-- A node has an eighteen-cell header and a separate array of its full
keys. The individual header words suffice to run the query program. -/
structure HeapNode {w : ℕ} (m : Mem w) (addr keyAddr : ℕ) (L : ProjectionLayout)
    (keys : List ℕ) (head : Block w) : Prop where
  header : m.heap addr = some head
  headerSize : 18 ≤ head.size
  firstWords : ∀ i (hi : i < L.firstWords.length), head.data i =
    .word (BitVec.ofNat w L.firstWords[i])
  secondWords : ∀ i (hi : i < L.secondWords.length), head.data (5 + i) =
    .word (BitVec.ofNat w L.secondWords[i])
  matchingWords : ∀ i (hi : i < (matchWords keys L.positions).length), head.data (11 + i) =
    .word (BitVec.ofNat w (matchWords keys L.positions)[i])
  mask : head.data 16 = .word (BitVec.ofNat w L.mask)
  pointer : head.data 17 = .ptr keyAddr
  keyBlock : KeyBlock m keyAddr keys

def finishHeader : Program := [.mov 29 27, .const 30 1, .const 31 1, .halt]

def loadNodeStages : List Program := loadHeaderCells 10 0 18 ++ [finishHeader]

def heapLookupStages : List Program := loadNodeStages ++ [lookupNode]

/-- Query a heap-stored fusion node. The only input registers are the
node pointer in register eight and the query word in register 28. -/
def lookupHeapNode : Program := [.const 32 1] ++ linkSequence 32 1 heapLookupStages ++ [.halt]

end DynStrings.Supplement.FusionFields

namespace DynStrings.Supplement.FusionFields

open scoped BigOperators

/-- Extract the highest differing bit from the full matched key and
adjust the query to the corresponding edge of its prefix block.
Register 27 records whether the first match was below the query. -/
def prepareRankQuery : Program :=
  [.const 1 1, .bin .sub 2 0 1, .load 3 29 2, .bin .ult 27 3 28,
   .bin .xor 6 28 3, .msb 6 6, .bnz 27 10, .bin .shr 28 28 6,
   .bin .shl 28 28 6, .halt, .bin .shl 7 1 6, .bin .sub 7 7 1,
   .bin .or 28 28 7, .halt]

end DynStrings.Supplement.FusionFields

namespace DynStrings.Supplement.FusionFields

open scoped BigOperators

def finishRank : Program := [.const 1 1, .bin .sub 0 0 1, .bin .add 0 0 27, .halt]

def rankStages : List Program :=
  matchStages ++ [prepareRankQuery] ++ matchStages ++ [finishRank]

/-- Search a nonempty, sorted fusion node. Two exact trie matches
determine the rank of an arbitrary full word. -/
def rankNode : Program := linkSequence 31 0 rankStages ++ [.halt]

end DynStrings.Supplement.FusionFields

namespace DynStrings.Supplement.FusionFields

open scoped BigOperators

def heapRankStages : List Program := loadNodeStages ++ [rankNode]

/-- Strict rank in a sorted heap-stored fusion node. Read its descriptor
from the same header as the exact lookup program. -/
def rankHeapNode : Program := [.const 32 1] ++ linkSequence 32 1 heapRankStages ++ [.halt]

end DynStrings.Supplement.FusionFields


