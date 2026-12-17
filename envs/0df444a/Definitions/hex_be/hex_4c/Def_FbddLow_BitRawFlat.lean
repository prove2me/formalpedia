-- Prove2me | Definitions.hex_be.hex_4c.Def_FbddLow_BitRawFlat
-- name    : FbddLow_BitRawFlat
-- status  : Definition
-- author  : @hao jia
-- created : 2026-12-17T06:21:55.222853+00:00
-- url     : https://prove2.me/theorems/be4cb046-1544-56ab-bbbb-52da9c71b75e
-- title:
--   Flat bitstring decoding and raw witness search
-- statement:
--   Parses each flat Boolean list as a fixed-dimension DAG payload, decodes and validates it into a Finset-free RawEncodedDag, then runs cap-aware encoded search on a pair of successfully decoded inputs. Parsing/decoding failure returns none (with the nested Option shape preserved); the counter composes the parser, raw decoder, and search's explicit abstract traces, not standard bit-machine complexity.
-- source:
--   Original P10 low-degree sparse-FBDD formalization, building on https://prove2.me/theorems/20163dc8-d2cd-579a-b18b-60bef95cdf78 and https://prove2.me/theorems/88f574f3-76c7-5e41-b67c-09c52c6a92a6 .

import Definitions.hex_51.hex_54.Def_FbddLow_BitRawDecode
import Definitions.hex_a5.hex_d7.Def_FbddLow_BitRawAlgorithm
import Definitions.hex_3e.hex_bb.Def_FbddLow_BinaryFlat

@[expose] public section

namespace FbddLow

/-- Decode a flat DAG into raw operations after validating its live bitmaps. -/
def decodeFlatDagRawTrace {n s : ℕ} (flat : List Bool) :
    Option (RawEncodedDag n s) × ℕ :=
  let parsed := unflattenDagBitsTrace (n := n) (s := s) flat
  match parsed.1 with
  | none => (none, parsed.2 + 1)
  | some bits =>
      let decoded := decodeDagRawTrace bits
      (decoded.1, parsed.2 + decoded.2 + 1)







/-- Parse and search without constructing live sets in the runtime path. -/
def flatRawWitnessTrace {n s m : ℕ} (left right : List Bool) (d S : ℕ) :
    Option (Option (List Bool)) × ℕ :=
  let a := decodeFlatDagRawTrace (n := n) (s := s) left
  let b := decodeFlatDagRawTrace (n := n) (s := m) right
  match a.1, b.1 with
  | some E, some F =>
      let run := BinaryStorage.rawCapAwareEncodedTrace E F d S
      (some run.1, a.2 + b.2 + run.2 + 2)
  | _, _ => (none, a.2 + b.2 + 2)











end FbddLow


