-- Prove2me | Definitions.hex_51.hex_54.Def_FbddLow_BitRawDecode
-- name    : FbddLow_BitRawDecode
-- status  : Definition
-- author  : @hao jia
-- created : 2026-12-17T05:16:18.569656+00:00
-- url     : https://prove2.me/theorems/51543873-3599-5bde-acc1-70175b1aa35c
-- title:
--   Decoding and validating raw DAG payloads
-- statement:
--   Combines a decoded root and operations into a RawEncodedDag only after root/live dimensions, the live-vector width check, operation-array size, and sequential raw-bitmap validation succeed. Live sets are checked from Boolean bitmaps and are not materialized as Finsets in the result. Its counter composes the documented component scan traces; it is not standard bit-machine complexity.
-- source:
--   Original P10 low-degree sparse-FBDD formalization, building on https://prove2.me/theorems/20163dc8-d2cd-579a-b18b-60bef95cdf78 and https://prove2.me/theorems/88f574f3-76c7-5e41-b67c-09c52c6a92a6 .

import Definitions.hex_ca.hex_44.Def_FbddLow_BitRaw
import Definitions.hex_6f.hex_3a.Def_FbddLow_BitFinish
import Definitions.hex_44.hex_40.Def_FbddLow_BitScanValidator

@[expose] public section

namespace FbddLow

/-- Finish raw decoding only after the live-bit table has valid dimensions.
The result stores no live `Finset`; validity is checked on raw bitmaps. -/
def decodeDagRawFinishTrace {n s : ℕ} (bits : EncodedDagBits n s)
    (root : Option (Fin s)) (ops : Option (Array (SparseBDD.Op n s)))
    (width : Bool) (_hwidthEq : width = liveVectorsWidthOk (n := n) bits.liveBits) :
    Option (RawEncodedDag n s) × ℕ :=
  if bits.rootBits.size = s then
    if bits.liveBits.size = s then
      if width = true then
        match root, ops with
        | some r, some o =>
            if o.size = s then
              let valid := decodedArraysValidScanTrace o bits.liveBits
              (if valid.1 then some ⟨r, o⟩ else none, 1 + valid.2)
            else (none, 1)
        | _, _ => (none, 1)
      else (none, 1)
    else (none, 1)
  else (none, 1)







/-- Flat-data graph decoder with Finset-free runtime validation and output.
Its counter still uses the abstract costs documented by the component scans. -/
def decodeDagRawTrace {n s : ℕ} (bits : EncodedDagBits n s) :
    Option (RawEncodedDag n s) × ℕ :=
  let rootRun := decodeFinBitsListTrace (N := s) bits.rootBits
  let opRun := decodeNodeArrayBitTrace bits.opBits
  let widthRun := liveVectorsWidthOkTrace (n := n) bits.liveBits
  let finish := decodeDagRawFinishTrace bits rootRun.1 opRun.1 widthRun.1
    (liveVectorsWidthOkTrace_fst bits.liveBits)
  (finish.1, 3 + rootRun.2 + opRun.2 + widthRun.2 + finish.2)










end FbddLow


