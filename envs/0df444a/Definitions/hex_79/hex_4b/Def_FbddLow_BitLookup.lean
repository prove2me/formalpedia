-- Prove2me | Definitions.hex_79.hex_4b.Def_FbddLow_BitLookup
-- name    : FbddLow_BitLookup
-- status  : Definition
-- author  : @hao jia
-- created : 2026-12-17T03:06:34.328479+00:00
-- url     : https://prove2.me/theorems/794baecd-1d6f-5883-ad4a-17d38a3ef10c
-- title:
--   Sequential array lookup trace
-- statement:
--   Reads an array entry at a natural-number index by converting the array to a list, constructing a unary index, and using the list read trace. The returned value uses the type's Inhabited fallback where needed. Its counter charges array-to-list traversal, index construction and traversal, and a fixed addition; copying the returned value is explicitly left to the caller.
-- source:
--   Original P10 low-degree sparse-FBDD formalization, building on https://prove2.me/theorems/20163dc8-d2cd-579a-b18b-60bef95cdf78 and https://prove2.me/theorems/88f574f3-76c7-5e41-b67c-09c52c6a92a6 .

import Definitions.hex_af.hex_5a.Def_FbddLow_BinaryMemo

@[expose] public section

namespace FbddLow

/-- Sequential array read through an explicitly built unary index. The trace
charges conversion to a reference list, construction and traversal of the
index, and does not assume constant-time random access. The cost of copying a
returned value is charged separately by the caller. -/
def rawArrayLookupTrace {α : Type} [Inhabited α] (xs : Array α) (i : ℕ) : α × ℕ :=
  let index := BinaryStorage.oneHotIndexTrace i
  let run := BinaryStorage.readTrace xs.toList index.1
  (run.1, xs.size + index.2 + run.2 + 1)








end FbddLow


