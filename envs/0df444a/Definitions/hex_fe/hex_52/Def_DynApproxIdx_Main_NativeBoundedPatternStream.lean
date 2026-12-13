-- Prove2me | Definitions.hex_fe.hex_52.Def_DynApproxIdx_Main_NativeBoundedPatternStream
-- name    : DynApproxIdx_Main_NativeBoundedPatternStream
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-13T15:47:18.764571+00:00
-- url     : https://prove2.me/theorems/fe52ba6f-e152-515f-8fb3-7db8b9dce2dd
-- title:
--   Stream oversized patterns without pattern-sized heap reservation
-- statement:
--   The original pattern length is required to fit in one RAM word, but the heap-buffer range is required only when the pattern length is at most the cutoff. Patterns longer than the cutoff are drained from the input tape without heap storage; patterns at or below the cutoff are copied into the bounded slice. Both branches consume exactly the pattern and preserve unrelated memory.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Query input and bounded-space handling for the fixed-scale index.

import Definitions.hex_c3.hex_e0.Def_DynApproxIdx_Main_NativeBoundedPatternBuffer

namespace DynApproxIdx.Main.NativeBoundedPatternStream
open RangeTree.RAM
open DynApproxIdx.Main.NativeBoundedPatternBuffer
open NativeNumericFormation (wordsAt)

/-- Corrected input contract: a heap slice is required to cover the pattern only on the
short-pattern branch. Oversized patterns still occupy an input word for their length, but
their symbols are consumed without a pattern-sized heap reservation. -/
structure Input (R base cutoff : ℕ) (P tail : List ℕ) (s : NatState) : Prop where
  registers : 64<R ∧ 128≤base ∧ cutoff<R
  lengthBound : P.length<R
  buffer : P.length≤cutoff → base+P.length<R
  length : s.mem 0=P.length
  threshold : s.mem 7=cutoff
  bufferBase : s.mem 16=base
  dataIn : s.input=P++tail
  letters : ∀j∈P,j<R

def Spec : Prop :=
  (∀ (R base cutoff : ℕ) (P tail : List ℕ) (s : NatState), Input R base cutoff P tail s →
    (cutoff<P.length → ∃d, BEval R program s (3*P.length+5) d ∧ d.mem 58=1 ∧
      d.input=tail ∧ d.output=s.output ∧ ∀j,j∉scratch → d.mem j=s.mem j) ∧
    (P.length≤cutoff → ∃d, BEval R program s (4*P.length+5) d ∧ d.mem 58=0 ∧
      wordsAt d.mem base P ∧ d.input=tail ∧ d.output=s.output ∧
      ∀j,j≠58 → j≠61 → j≠62 → (j<base ∨ base+P.length≤j) → d.mem j=s.mem j)) ∧ program.room
end DynApproxIdx.Main.NativeBoundedPatternStream


