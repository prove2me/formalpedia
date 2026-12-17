-- Prove2me | Definitions.hex_8c.hex_6d.Def_FbddLow_BitSetDecode
-- name    : FbddLow_BitSetDecode
-- status  : Definition
-- author  : @hao jia
-- created : 2026-12-17T03:13:13.158276+00:00
-- url     : https://prove2.me/theorems/8c6d4bf2-ef72-5baa-bf49-d203c7168f28
-- title:
--   Decoding set coordinates from a bit vector
-- statement:
--   Pairs the finite coordinate range 0 through n−1 with the Boolean list and returns, in order, precisely the Fin n coordinates whose paired bit is true. This definition uses list zipping and filtering rather than array indexing or a runtime Finset.
-- source:
--   Original P10 low-degree sparse-FBDD formalization, building on https://prove2.me/theorems/20163dc8-d2cd-579a-b18b-60bef95cdf78 and https://prove2.me/theorems/88f574f3-76c7-5e41-b67c-09c52c6a92a6 .

import Definitions.hex_1a.hex_88.Def_FbddLow_BitEncoding

@[expose] public section

namespace FbddLow

/-- Sequentially pair the finite coordinate range with the raw bits and retain
the set coordinates. This decoder uses `Array.toList` and list operations,
without array indexing or a runtime `Finset`. -/
def decodeBitIndices {n : ℕ} (bits : BitWord) : List (Fin n) :=
  ((List.finRange n).zip bits.toList).filterMap fun (i, b) =>
    if b then some i else none























end FbddLow


