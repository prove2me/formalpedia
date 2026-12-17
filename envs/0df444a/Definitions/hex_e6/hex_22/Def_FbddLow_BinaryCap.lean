-- Prove2me | Definitions.hex_e6.hex_22.Def_FbddLow_BinaryCap
-- name    : FbddLow_BinaryCap
-- status  : Definition
-- author  : @hao jia
-- created : 2026-12-17T05:21:37.067201+00:00
-- url     : https://prove2.me/theorems/e622cddd-2a5b-5320-aeac-21d28cab66dd
-- title:
--   Binary sparsity-cap computation and trace
-- statement:
--   `capBitsTrace` constructs the little-endian bit representation of 4·(n·S²+1) using traced binary conversion, schoolbook multiplication, and addition; `capValueTrace` converts those bits to the numeric loop limit. `capAwareEncodedTrace` then translates the explicit operation arrays to bit nodes and runs the algorithm with that computed cap. The returned counts are charges in the explicit trace model and do not assert standard bit-machine complexity.
-- source:
--   Original P10 low-degree sparse-FBDD formalization, building on https://prove2.me/theorems/20163dc8-d2cd-579a-b18b-60bef95cdf78 and https://prove2.me/theorems/88f574f3-76c7-5e41-b67c-09c52c6a92a6 .

import Definitions.hex_c7.hex_52.Def_FbddLow_BinaryPolynomial

@[expose] public section

namespace FbddLow.BinaryStorage

open FbddLow.BinaryOps

/-- Schoolbook multiplication of little-endian bit streams. The recursive
result is shared; every addition uses the previously verified bit adder. -/
def mulBitsTrace (a : List Bool) : List Bool → List Bool × ℕ
  | [] => ([], 1)
  | b :: bs =>
      let previous := mulBitsTrace a bs
      let shifted := false :: previous.1
      if b then
        let sum := addTrace (max a.length shifted.length) a shifted false
        (sum.1, previous.2 + sum.2 + a.length + shifted.length + 4)
      else
        (shifted, previous.2 + 2)







/-- Compute 4*(n*S*S+1) with actual binary multiplication and addition.
Inputs are converted from their unary counts using previously traced routines. -/
def capBitsTrace (n S : ℕ) : List Bool × ℕ :=
  let nb := modulusWireTrace n
  let sb := modulusWireTrace S
  let square := mulBitsTrace sb.1 sb.1
  let product := mulBitsTrace nb.1 square.1
  let sum := addTrace (max product.1.length 1) product.1 [true] false
  (false :: false :: sum.1,
    nb.2 + sb.2 + square.2 + product.2 + sum.2 + product.1.length + 4)





def capBitsCostBound (n S : ℕ) : ℕ :=
  ((n + 1) + (n + 1) * (n + 2) + 1) +
  ((S + 1) + (S + 1) * (S + 2) + 1) +
  (S + 1) * (10 * (n + 6 * S + 10) + 5) +
  (3 * S + 2) * (10 * (n + 6 * S + 10) + 5) +
  (1 + 8 * (n + 6 * S + 10)) + (n + 6 * S + 10) + 4



/-- Read a unary list's length, charging a conservative number of Boolean
counter steps at every increment rather than treating increment as free. -/
def unaryLengthTrace : List Bool → ℕ × ℕ
  | [] => (0, 1)
  | _ :: bs =>
      let tail := unaryLengthTrace bs
      (tail.1 + 1, tail.2 + tail.1 + 2)





/-- Construct the numeric loop limit from its computed binary bits via an
explicit one-hot stream and a traced unary-length scan. -/
def capValueTrace (n S : ℕ) : ℕ × ℕ :=
  let bits := capBitsTrace n S
  let index := bitsToIndexTrace bits.1
  let count := unaryLengthTrace index.1.tail
  (count.1, bits.2 + index.2 + count.2 + 1)





/-- End-to-end work after the explicit graph structures have been decoded,
including a separately traced computation of the modulus search cap. -/
def capAwareEncodedTrace {n s m : ℕ}
    (E : ArrayEncodedDag n s) (F : ArrayEncodedDag n m) (d S : ℕ) :
    Option (List Bool) × ℕ :=
  let cap := capValueTrace n S
  let left := opsBitNodeTrace E.opData.toList
  let right := opsBitNodeTrace F.opData.toList
  let answer := fullBitAlgorithmWithCapTrace left.1 right.1 n s m d cap.1 E.root.val F.root.val
  (answer.1, cap.2 + left.2 + right.2 + s + m + answer.2 + 2)











noncomputable section

def capBitsCostPoly (n S : CostPoly) : CostPoly :=
  ((n + 1) + (n + 1) * (n + 2) + 1) +
  ((S + 1) + (S + 1) * (S + 2) + 1) +
  (S + 1) * (10 * (n + 6 * S + 10) + 5) +
  (3 * S + 2) * (10 * (n + 6 * S + 10) + 5) +
  (1 + 8 * (n + 6 * S + 10)) + (n + 6 * S + 10) + 4

def capAwareCostPoly : CostPoly :=
  let n := costVar 0
  let S := costVar 4
  let cap := 4 * (n * (S * S) + 1)
  capBitsCostPoly n S + 4 * (n + 6 * S + 7) * (cap + 1) +
    (cap + 1) ^ 2 + 1 + encodedAlgorithmCostPoly + 1





end


















end FbddLow.BinaryStorage


