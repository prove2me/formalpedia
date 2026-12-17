-- Prove2me | Definitions.hex_7d.hex_bd.Def_FbddLow_BitThresholdFlat
-- name    : FbddLow_BitThresholdFlat
-- status  : Definition
-- author  : @hao jia
-- created : 2026-12-17T06:57:11.808652+00:00
-- url     : https://prove2.me/theorems/7dbdf844-b9b9-5cba-88bd-8a8f533144c9
-- title:
--   Flat raw search with a bit-encoded threshold
-- statement:
--   Normalizes a little-endian threshold stream by capping its decoded value at n, then passes that bounded degree threshold with the two flat DAG inputs and numeric sparsity bound S to the raw flat witness search. The returned result is unchanged from that search; the trace adds threshold-normalization and composition charges in the explicit model, not standard bit-machine complexity.
-- source:
--   Original P10 low-degree sparse-FBDD formalization, building on https://prove2.me/theorems/20163dc8-d2cd-579a-b18b-60bef95cdf78 and https://prove2.me/theorems/88f574f3-76c7-5e41-b67c-09c52c6a92a6 .

import Definitions.hex_ba.hex_67.Def_FbddLow_BitThreshold

@[expose] public section

namespace FbddLow

open FbddLow.BinaryOps

/-- Read a little-endian threshold stream, clamp it to n, and search using
that bounded threshold. The returned counter includes normalization. -/
def flatRawWitnessBitsThresholdTrace {n s m : ℕ}
    (left right dBits : List Bool) (S : ℕ) : Option (Option (List Bool)) × ℕ :=
  let threshold := BinaryStorage.thresholdValueTrace n dBits
  let result := flatRawWitnessTrace (n := n) (s := s) (m := m) left right threshold.1 S
  (result.1, threshold.2 + result.2 + 1)








end FbddLow


