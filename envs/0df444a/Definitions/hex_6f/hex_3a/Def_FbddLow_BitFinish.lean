-- Prove2me | Definitions.hex_6f.hex_3a.Def_FbddLow_BitFinish
-- name    : FbddLow_BitFinish
-- status  : Definition
-- author  : @hao jia
-- created : 2026-12-17T04:26:05.306331+00:00
-- url     : https://prove2.me/theorems/6f3a58fa-1260-5240-9537-f004db2d44a3
-- title:
--   Finalizing bit-decoded DAG components
-- statement:
--   Combines a decoded root and operation array with decoded live sets, returning an ArrayEncodedDag only when the root/live dimensions, operation-table size, and bit-level live-set validation pass. The complete bit decoder reuses the supplied root, operation, and width-check results; reported counts sum the component traces and explicit finalization charges, not standard bit-machine complexity.
-- source:
--   Original P10 low-degree sparse-FBDD formalization, building on https://prove2.me/theorems/20163dc8-d2cd-579a-b18b-60bef95cdf78 and https://prove2.me/theorems/88f574f3-76c7-5e41-b67c-09c52c6a92a6 .

import Definitions.hex_40.hex_a2.Def_FbddLow_BitValidator
import Definitions.hex_28.hex_6f.Def_FbddLow_BitNodeDecode

@[expose] public section

namespace FbddLow

/-- Construct the checked DAG using the bit-level live-set validator. The
count includes the existing abstract live-set decoder; array lookup, finite
index operations, and decoder internals still require a bit-cost simulation. -/
def decodedDagFinishBitTrace {n s : ℕ} (root : Fin s)
    (ops : Array (SparseBDD.Op n s)) (liveBits : Array BitWord)
    (hs : liveBits.size = s) (hwidth : liveVectorsWidthOk (n := n) liveBits = true) :
    Option (ArrayEncodedDag n s) × ℕ :=
  let liveRun := decodeFinsetBitsArrayTrace (n := n) liveBits
  let validation := decodedArraysValidBitTrace ops liveBits
  let result :=
    if hOps : ops.size = s then
      if hValid : validation.1 = true then
        have hLive : liveRun.1.size = s := by
          change (decodeFinsetBitsArrayTrace (n := n) liveBits).1.size = s
          rw [decodeFinsetBitsArrayTrace_fst]
          simpa using hs
        have hValidB : decodedArraysValidB ops liveRun.1 = true := by
          change decodedArraysValidB ops (decodeFinsetBitsArrayTrace (n := n) liveBits).1 = true
          rw [decodeFinsetBitsArrayTrace_fst]
          rw [← decodedArraysValidBitTrace_matches_checked ops liveBits hs hwidth]
          exact hValid
        some ⟨root, ops, liveRun.1, hOps, hLive,
          (decodedArraysValidB_iff ops liveRun.1).mp hValidB⟩
      else none
    else none
  (result, 1 + liveRun.2 + validation.2)





/-- The conditional finalizer reuses already-computed decoders and width test. -/
def decodeDagBitFinishTrace {n s : ℕ} (bits : EncodedDagBits n s)
    (root : Option (Fin s)) (ops : Option (Array (SparseBDD.Op n s)))
    (width : Bool) (hwidthEq : width = liveVectorsWidthOk (n := n) bits.liveBits) :
    Option (ArrayEncodedDag n s) × ℕ :=
  if bits.rootBits.size = s then
    if hs : bits.liveBits.size = s then
      if hw : width = true then
        have hwidth : liveVectorsWidthOk (n := n) bits.liveBits = true :=
          hwidthEq.symm.trans hw
        match root, ops with
        | some r, some o => decodedDagFinishBitTrace r o bits.liveBits hs hwidth
        | _, _ => (none, 1)
      else (none, 1)
    else (none, 1)
  else (none, 1)

/-- Decode using the raw-bit validator after the same width checks as the
original decoder. The traced count retains the abstract operations documented
by decodedDagFinishBitTrace. -/
def decodeDagBitsBitTrace {n s : ℕ} (bits : EncodedDagBits n s) :
    Option (ArrayEncodedDag n s) × ℕ :=
  let rootRun := decodeFinBitsListTrace (N := s) bits.rootBits
  let opRun := decodeNodeArrayBitTrace bits.opBits
  let widthRun := liveVectorsWidthOkTrace (n := n) bits.liveBits
  let finish := decodeDagBitFinishTrace bits rootRun.1 opRun.1 widthRun.1
    (liveVectorsWidthOkTrace_fst bits.liveBits)
  (finish.1, 3 + rootRun.2 + opRun.2 + widthRun.2 + finish.2)















end FbddLow


