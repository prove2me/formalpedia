-- Prove2me | Definitions.hex_2c.hex_c9.Def_FbddLow_BinaryPrepare
-- name    : FbddLow_BinaryPrepare
-- status  : Definition
-- author  : @hao jia
-- created : 2026-12-17T03:07:13.380381+00:00
-- url     : https://prove2.me/theorems/2cc9197c-c649-5feb-ae4a-55a1b07b7bbc
-- title:
--   Prepared bit-wire query and input conversions
-- statement:
--   `succBitsTrace` increments a canonical little-endian bit stream, while `indexBitsTrace` converts a one-hot index to binary. `wireRangeTrace` builds the ordered one-hot/binary pairs from zero to n−1; `degreeWireTrace` and `modulusWireTrace` prepare degree and modulus streams. `preparedQueryBitTrace` prepares degree, residue, modulus, root, and query-degree wires, then builds and scans the two memo tables for the query. Its returned count follows the listed explicit conversion and algorithm traces; it is not standard bit-machine complexity.
-- source:
--   Original P10 low-degree sparse-FBDD formalization, building on https://prove2.me/theorems/20163dc8-d2cd-579a-b18b-60bef95cdf78 and https://prove2.me/theorems/88f574f3-76c7-5e41-b67c-09c52c6a92a6 .

import Definitions.hex_5f.hex_f7.Def_FbddLow_BinaryQuery

@[expose] public section

namespace FbddLow.BinaryStorage

open FbddLow.BinaryOps

/-- Increment a canonical little-endian binary number, charging one step per
visited bit. The recursion follows the actual carry chain. -/
def succBitsTrace : List Bool → List Bool × ℕ
  | [] => ([true], 1)
  | false :: xs => (true :: xs, 1)
  | true :: xs =>
      let tail := succBitsTrace xs
      (false :: tail.1, tail.2 + 1)





/-- Convert a one-hot index to canonical binary by counting its false prefix.
Both the unary scan and every bit of every carry are charged. -/
def indexBitsTrace : List Bool → List Bool × ℕ
  | [] => ([], 1)
  | true :: _ => ([], 1)
  | false :: rest =>
      let previous := indexBitsTrace rest
      let next := succBitsTrace previous.1
      (next.1, previous.2 + next.2 + 1)





/-- Generate all one-hot/binary pairs in increasing order. Appending to the
list is explicitly charged by its length; each binary word is constructed by
the counted unary-to-binary conversion. -/
def wireRangeTrace : ℕ → List ResidueWire × ℕ
  | 0 => ([], 1)
  | n + 1 =>
      let previous := wireRangeTrace n
      let index := oneHotIndexTrace n
      let binary := indexBitsTrace index.1
      (previous.1 ++ [(index.1, binary.1)],
        previous.2 + index.2 + binary.2 + previous.1.length + 2)









def degreeWireTrace (d : ℕ) : List (List Bool) × ℕ :=
  let wires := wireRangeTrace (d + 1)
  let degrees := mapBitTrace (fun w : ResidueWire => (w.1, 1)) wires.1
  (degrees.1, wires.2 + degrees.2 + 1)





def modulusWireTrace (p : ℕ) : List Bool × ℕ :=
  let index := oneHotIndexTrace p
  let bits := indexBitsTrace index.1
  (bits.1, index.2 + bits.2 + 1)





/-- The build/query work bound, separated out so preparation is charged
exactly once in the enclosing trace. -/
def bitBuildCostBound (n s m d p : ℕ) : ℕ :=
  (s * ((d + 1) * (p + 1) + 1) +
    s * (s * ((d + 1) * (p * (cellBitCostBound n s d p + 1) + 1) + 1) + 1)) +
  (m * ((d + 1) * (p + 1) + 1) +
    m * (m * ((d + 1) * (p * (cellBitCostBound n m d p + 1) + 1) + 1) + 1)) +
  (p * (diffCellBitCostBound n s m d p + 1) + 1) + 1

def preparedQueryBitTrace (nodesL nodesR : List BitNode) (zero : List Bool)
    (d p rootL rootR degree tL tR : ℕ) : Bool × ℕ :=
  let degrees := degreeWireTrace d
  let residues := wireRangeTrace p
  let modulus := modulusWireTrace p
  let l := oneHotIndexTrace rootL
  let r := oneHotIndexTrace rootR
  let k := oneHotIndexTrace degree
  let answer := buildAndScanBitTrace nodesL nodesR zero degrees.1 modulus.1
    residues.1 l.1 r.1 k.1 tL tR
  (answer.1, degrees.2 + residues.2 + modulus.2 + l.2 + r.2 + k.2 + answer.2 + 1)



def preparedQueryBitCostBound (n s m d p : ℕ) : ℕ :=
  ((d + 2) ^ 4 + 2 * (d + 1) + 1) + (p + 1) ^ 4 +
  ((p + 1) + (p + 1) * (p + 2) + 1) + s + m + (d + 1) +
  bitBuildCostBound n s m d p + 1

















end FbddLow.BinaryStorage


