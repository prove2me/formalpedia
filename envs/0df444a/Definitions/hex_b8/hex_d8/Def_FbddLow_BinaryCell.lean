-- Prove2me | Definitions.hex_b8.hex_d8.Def_FbddLow_BinaryCell
-- name    : FbddLow_BinaryCell
-- status  : Definition
-- author  : @hao jia
-- created : 2026-12-17T02:21:12.305063+00:00
-- url     : https://prove2.me/theorems/b8d83132-ca3d-57f0-8f34-44d5377e6d38
-- title:
--   Bit-stream recurrence cell
-- statement:
--   `cellBitTrace` evaluates one already-decoded node against a zero-membership stream and a bit-encoded memo table, returning a Boolean. For an output node it returns the output bit conjoined with the degree-zero and residue-zero flags. For a test node it reads the low-child memo value, returns it when the variable is zero-restricted or the degree is zero, and otherwise computes the shifted residue and returns the XOR of that base value, the low-child value at degree minus one and shifted residue, and the corresponding high-child value. The local trace excludes graph decoding and construction of the surrounding table; its count is only the explicit trace model's count, not standard bit-machine complexity.
-- source:
--   Original P10 low-degree sparse-FBDD formalization, building on https://prove2.me/theorems/20163dc8-d2cd-579a-b18b-60bef95cdf78 and https://prove2.me/theorems/88f574f3-76c7-5e41-b67c-09c52c6a92a6 .

import Definitions.hex_74.hex_2a.Def_FbddLow_BinaryIndex
import Definitions.hex_e8.hex_94.Def_FbddLow_BinaryBridge

@[expose] public section

namespace FbddLow.BinaryStorage

open FbddLow.BinaryOps

/-- Repeated modular doubling controlled directly by a one-hot exponent.
This avoids decoding the exponent to an uncharged machine integer. -/
def powTwoOneHotTrace (p : List Bool) : List Bool → List Bool × ℕ
  | [] => reduceBitsTrace p [true]
  | true :: _ => reduceBitsTrace p [true]
  | false :: rest =>
      let previous := powTwoOneHotTrace p rest
      let doubled := addResidueBitsTrace p previous.1 previous.1
      (doubled.1, previous.2 + doubled.2 + 1)



def shiftOneHotTrace (p r exponent : List Bool) : List Bool × ℕ :=
  let power := powTwoOneHotTrace p exponent
  let shifted := subResidueBitsTrace p r power.1
  (shifted.1, power.2 + shifted.2 + 1)



/-- A decoded node carrying its variable and child positions as one-hot
streams. Bit encoding/decoding of the graph is proved separately. -/
inductive BitNode where
  | out : Bool → BitNode
  | test : List Bool → List Bool → List Bool → BitNode

def nodeBits {n s : ℕ} : SparseBDD.Op n s → BitNode
  | .out b => .out b
  | .test i l u => .test (oneHotIndex i.val) (oneHotIndex l.val) (oneHotIndex u.val)

/-- Execute one recurrence cell using bit-stream membership, memo reads,
modular arithmetic and binary-to-one-hot conversion. The node is supplied
already decoded; constructing or decoding the whole graph and the surrounding
table are not included in this local trace. -/
def cellBitTrace (node : BitNode) (zero : List Bool) (table : List (List (List Bool)))
    (degree residue p residueBinary : List Bool) : Bool × ℕ :=
  match node with
  | .out b => (b && degree.headD false && residue.headD false, 4)
  | .test varBits low high =>
      let zeroMember := readTrace zero varBits
      let base := getMemoBitTrace table low degree residue
      if zeroMember.1 then (base.1, zeroMember.2 + base.2 + 2)
      else if degree.headD false then (base.1, zeroMember.2 + base.2 + 3)
      else
        let shift := shiftOneHotTrace p residueBinary varBits
        let shiftedIndex := bitsToIndexTrace shift.1
        let l := getMemoBitTrace table low degree.tail shiftedIndex.1
        let u := getMemoBitTrace table high degree.tail shiftedIndex.1
        (base.1 != (l.1 != u.1),
          zeroMember.2 + base.2 + shift.2 + shiftedIndex.2 + l.2 + u.2 + 6)



/-- Polynomial upper bound for the operations traced inside one encoded cell.
It does not include graph decoding or construction of the surrounding table. -/
def cellBitCostBound (n s d p : ℕ) : ℕ :=
  let u := n + s + d + p + 10
  2 * (u + 1) + 3 * (6 * u + 9) +
    ((n + 1) * (40 * (p + n) + 50) + 48 * (2 * p + n + 4) + 8) +
    4 * (2 * p + n + 5) * (p + 1) + 10












end FbddLow.BinaryStorage


