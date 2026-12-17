-- Prove2me | Definitions.hex_68.hex_db.Def_FbddLow_UnarySparseBitsFlat
-- name    : FbddLow_UnarySparseBitsFlat
-- status  : Definition
-- author  : @hao jia
-- created : 2026-12-17T07:13:43.363149+00:00
-- url     : https://prove2.me/theorems/68db1929-e963-5dd5-bd50-b1c5a62e129a
-- title:
--   Flat raw search with sparsity bound encoded by bitstring length
-- statement:
--   Interprets the length of the sparseCells Boolean list as the numeric sparsity bound, ignoring its bit values, charges the unary-length read, and invokes flat raw search with the supplied little-endian degree-threshold stream. Its counter composes the unary-length and threshold/raw-search traces in the explicit model, not standard bit-machine complexity.
-- source:
--   Original P10 low-degree sparse-FBDD formalization, building on https://prove2.me/theorems/20163dc8-d2cd-579a-b18b-60bef95cdf78 and https://prove2.me/theorems/88f574f3-76c7-5e41-b67c-09c52c6a92a6 .

import Definitions.hex_7d.hex_bd.Def_FbddLow_BitThresholdFlat

@[expose] public section

namespace FbddLow

open FbddLow.BinaryOps

/-- The sparsity bound is represented by the length of an input bit stream;
its bit values are ignored. Reading this unary length is charged. -/
def flatRawWitnessUnarySparseBitsTrace {n s m : ℕ}
    (left right dBits sparseCells : List Bool) : Option (Option (List Bool)) × ℕ :=
  let bound := BinaryStorage.unaryLengthTrace sparseCells
  let result := flatRawWitnessBitsThresholdTrace (n := n) (s := s) (m := m)
    left right dBits bound.1
  (result.1, bound.2 + result.2 + 1)

















end FbddLow


