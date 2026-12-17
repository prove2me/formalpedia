-- Prove2me | Definitions.hex_a5.hex_d7.Def_FbddLow_BitRawAlgorithm
-- name    : FbddLow_BitRawAlgorithm
-- status  : Definition
-- author  : @hao jia
-- created : 2026-12-17T06:05:12.609265+00:00
-- url     : https://prove2.me/theorems/a5d77093-597b-57b1-b3b5-df9c35f26a04
-- title:
--   Cap-aware search on raw DAG payloads
-- statement:
--   Runs the cap-aware encoded search using the roots and operation arrays of two RawEncodedDag inputs, after tracing conversion of their operation lists and computation of the cap from n and numeric S. The degree bound d and S are natural-number inputs here, not bitstrings decoded by this function. The returned counter is the sum of these component traces and explicit size/fixed charges in the model, not standard bit-machine complexity.
-- source:
--   Original P10 low-degree sparse-FBDD formalization, building on https://prove2.me/theorems/20163dc8-d2cd-579a-b18b-60bef95cdf78 and https://prove2.me/theorems/88f574f3-76c7-5e41-b67c-09c52c6a92a6 .

import Definitions.hex_ca.hex_44.Def_FbddLow_BitRaw
import Definitions.hex_47.hex_6e.Def_FbddLow_BinaryWitness

@[expose] public section

namespace FbddLow.BinaryStorage

/-- Run the cap-aware encoded search directly on raw DAG payloads.  The
runtime reads only roots and operation arrays; live sets are not materialized.
The natural-number parameters `d` and `S` are numeric inputs to this traced
algorithm (not bit strings decoded here). -/
def rawCapAwareEncodedTrace {n s m : ℕ}
    (E : RawEncodedDag n s) (F : RawEncodedDag n m) (d S : ℕ) :
    Option (List Bool) × ℕ :=
  let cap := capValueTrace n S
  let left := opsBitNodeTrace E.opData.toList
  let right := opsBitNodeTrace F.opData.toList
  let answer := fullBitAlgorithmWithCapTrace left.1 right.1 n s m d cap.1 E.root.val F.root.val
  (answer.1, cap.2 + left.2 + right.2 + s + m + answer.2 + 2)











end FbddLow.BinaryStorage

end


