-- Prove2me | Definitions.hex_f3.hex_62.Def_FbddLow_BitOneHot
-- name    : FbddLow_BitOneHot
-- status  : Definition
-- author  : @hao jia
-- created : 2026-12-17T03:30:59.153903+00:00
-- url     : https://prove2.me/theorems/f3623a3f-2018-5fb9-ac51-d9b63b432472
-- title:
--   One-hot finite-index decoding by bit scan
-- statement:
--   For an N-bit Boolean array, rejects a width mismatch and otherwise returns the unique set coordinate as Fin N exactly when the scan finds one true bit; zero or multiple true bits are rejected. The trace includes array-to-list conversion, the count/first-position scan, and the coordinate-extraction pass, with the stated unary representation charge. This is an explicit abstract count, not standard bit-machine complexity.
-- source:
--   Original P10 low-degree sparse-FBDD formalization, building on https://prove2.me/theorems/20163dc8-d2cd-579a-b18b-60bef95cdf78 and https://prove2.me/theorems/88f574f3-76c7-5e41-b67c-09c52c6a92a6 .

import Definitions.hex_8c.hex_6d.Def_FbddLow_BitSetDecode

@[expose] public section

namespace FbddLow

/-- Scan a Boolean list once.  The state records the number of true bits and
    the first true-bit position; the final component charges one list-cell
    read, branch, state update, and position increment per element. -/
def scanOneHotList (N : Nat) : List Bool → Nat → Nat → Option Nat →
    (Nat × Option Nat) × Nat
  | [], _, count, first => ((count, first), 0)
  | bit :: rest, position, count, first =>
      let nextCount := if bit then count + 1 else count
      let nextFirst := if bit then (first.orElse fun _ => some position) else first
      let tail := scanOneHotList N rest (position + 1) nextCount nextFirst
      -- Besides the four discrete steps, charge N+1 for each counter
      -- increment (position and, when set, the true-bit count).
      (tail.1, tail.2 + 4 + 2 * (N + 1))


/-- Number of true bits in a list, used to state the multiple-true case. -/
def boolTrueCount : List Bool → Nat
  | [] => 0
  | true :: rest => boolTrueCount rest + 1
  | false :: rest => boolTrueCount rest























/-- Executable one-hot decoding. It counts set bits with the direct Boolean-list
    scan, then extracts the sole finite coordinate from a Finset-free list pass. -/
def decodeFinBitsList {N : ℕ} (bits : BitWord) : Option (Fin N) :=
  if bits.size = N then
    let result := scanOneHotList N bits.toList 0 0 none
    if result.1.1 = 1 then (decodeBitIndices (n := N) bits).head? else none
  else none

/-- Cost accounting includes array-to-list conversion and the scan, plus the
    finRange/zip/filterMap extraction pass. Its representation charge assumes
    constructing each returned `Fin N` costs at most `N+1` unary units. -/
def decodeFinBitsListTrace {N : ℕ} (bits : BitWord) : Option (Fin N) × ℕ :=
  if bits.size = N then
    let result := scanOneHotList N bits.toList 0 0 none
    let coords := decodeBitIndices (n := N) bits
    let value := if result.1.1 = 1 then coords.head? else none
    (value, 1 + bits.size + result.2 + 5 * N + N * (N + 1) + 1)
  else (none, 1)


































end FbddLow


