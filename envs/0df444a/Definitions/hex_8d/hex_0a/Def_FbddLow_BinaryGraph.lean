-- Prove2me | Definitions.hex_8d.hex_0a.Def_FbddLow_BinaryGraph
-- name    : FbddLow_BinaryGraph
-- status  : Definition
-- author  : @hao jia
-- created : 2026-12-17T04:13:39.59435+00:00
-- url     : https://prove2.me/theorems/8d0a1a17-a71c-5f35-84dc-aa4fbb10e2bc
-- title:
--   Graph-operation bit-node conversion and encoded runner
-- statement:
--   `opBitNodeTrace` translates an output operation directly to a bit node and a test operation to a bit node whose variable and child indices are one-hot Boolean streams, charging the emitted conversions. `opsBitNodeTrace` maps this over a list. `encodedAlgorithmTrace` converts the two explicit operation arrays, runs `fullBitAlgorithmTrace` using their roots, and includes traversal charges for materializing the operation lists. Counts are for these explicit trace definitions, not standard bit-machine complexity.
-- source:
--   Original P10 low-degree sparse-FBDD formalization, building on https://prove2.me/theorems/20163dc8-d2cd-579a-b18b-60bef95cdf78 and https://prove2.me/theorems/88f574f3-76c7-5e41-b67c-09c52c6a92a6 .

import Definitions.hex_1f.hex_32.Def_FbddLow_BinaryFinal

@[expose] public section

namespace FbddLow.BinaryStorage

/-- Translate one decoded operation into the exact shorter one-hot streams
consumed by the bit-table algorithm. All emitted one-hot bits are charged. -/
def opBitNodeTrace {n s : ℕ} : SparseBDD.Op n s → BitNode × ℕ
  | .out b => (.out b, 1)
  | .test i l r =>
      let v := oneHotIndexTrace i.val
      let lo := oneHotIndexTrace l.val
      let hi := oneHotIndexTrace r.val
      (.test v.1 lo.1 hi.1, v.2 + lo.2 + hi.2 + 1)





def opsBitNodeTrace {n s : ℕ} (ops : List (SparseBDD.Op n s)) : List BitNode × ℕ :=
  mapBitTrace opBitNodeTrace ops





/-- Run from already decoded explicit arrays; charge one traversal for
materializing each operation list in addition to each node's translation. -/
def encodedAlgorithmTrace {n s m : ℕ}
    (E : ArrayEncodedDag n s) (F : ArrayEncodedDag n m) (d S : ℕ) :
    Option (List Bool) × ℕ :=
  let left := opsBitNodeTrace E.opData.toList
  let right := opsBitNodeTrace F.opData.toList
  let answer := fullBitAlgorithmTrace left.1 right.1 n s m d S E.root.val F.root.val
  (answer.1, left.2 + right.2 + s + m + answer.2 + 1)


















end FbddLow.BinaryStorage


