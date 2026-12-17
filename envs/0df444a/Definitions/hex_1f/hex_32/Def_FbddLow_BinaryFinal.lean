-- Prove2me | Definitions.hex_1f.hex_32.Def_FbddLow_BinaryFinal
-- name    : FbddLow_BinaryFinal
-- status  : Definition
-- author  : @hao jia
-- created : 2026-12-17T03:59:54.141661+00:00
-- url     : https://prove2.me/theorems/1f32bda3-8721-5ea3-a5e4-aa3fadd3898b
-- title:
--   Full bit-stream algorithm and restriction witness
-- statement:
--   `fullBitAlgorithmWithCapTrace` starts with an all-false restriction mask and searches degrees using the caller-supplied cap. If no degree succeeds it returns `none`; otherwise it visits variables 0 through n−1 with the greedy mask update and returns the complement of the resulting mask as a Boolean-list witness. `fullBitAlgorithmTrace` supplies `SparseBDD.cap n S` as the cap. Its counters charge only the actions represented by these explicit traces after graph-node decoding, not input parsing, cap construction, or standard bit-machine complexity.
-- source:
--   Original P10 low-degree sparse-FBDD formalization, building on https://prove2.me/theorems/20163dc8-d2cd-579a-b18b-60bef95cdf78 and https://prove2.me/theorems/88f574f3-76c7-5e41-b67c-09c52c6a92a6 .

import Definitions.hex_84.hex_ac.Def_FbddLow_BinaryLeast

@[expose] public section

namespace FbddLow.BinaryStorage

/-- Construct an initial false restriction mask, counting each emitted bit. -/
def falseMaskTrace : ℕ → List Bool × ℕ
  | 0 => ([], 1)
  | n + 1 =>
      let tail := falseMaskTrace n
      (false :: tail.1, tail.2 + 1)













/-- Actual bit-list runner after the graph's node wires have been decoded.
The caller supplies its computed modulus-search cap. -/
def fullBitAlgorithmWithCapTrace (nodesL nodesR : List BitNode)
    (n s m d cap rootL rootR : ℕ) : Option (List Bool) × ℕ :=
  let empty := falseMaskTrace n
  let least := leastDegreeBitTrace nodesL nodesR empty.1 d cap rootL rootR s m
  match least.1 with
  | none => (none, empty.2 + least.2 + 1)
  | some k =>
      let vars := rangeTrace n
      let mask := greedyRunBitTrace nodesL nodesR d cap rootL rootR k s m vars.1 empty.1
      let witness := mapBitTrace (fun b : Bool => (!b, 1)) mask.1
      (some witness.1, empty.2 + least.2 + vars.2 + mask.2 + witness.2 + 1)

/-- Specification-facing entry point for the usual sparsity cap. -/
def fullBitAlgorithmTrace (nodesL nodesR : List BitNode)
    (n s m d S rootL rootR : ℕ) : Option (List Bool) × ℕ :=
  fullBitAlgorithmWithCapTrace nodesL nodesR n s m d (SparseBDD.cap n S) rootL rootR



/-- Bound for the traced graph-algorithm actions after node decoding; this does
not include parsing input wires or constructing the numeric cap parameter. -/
def fullBitAlgorithmCostBound (n s m d S : ℕ) : ℕ :=
  (n + 1) + ((d + 2) ^ 2 + (d + 1) * (boundedDegreeBitCostBound n s m d S + 1) + 2) +
  (n + 1) ^ 2 + (n * (boundedDegreeBitCostBound n s m d S + 3 * n + 7) + 1) +
  2 * n + 1


















end FbddLow.BinaryStorage


