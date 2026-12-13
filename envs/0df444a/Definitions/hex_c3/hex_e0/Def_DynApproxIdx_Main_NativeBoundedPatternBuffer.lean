-- Prove2me | Definitions.hex_c3.hex_e0.Def_DynApproxIdx_Main_NativeBoundedPatternBuffer
-- name    : DynApproxIdx_Main_NativeBoundedPatternBuffer
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-13T15:44:15.250774+00:00
-- url     : https://prove2.me/theorems/c3e01dc4-a705-5500-8c47-97ef22c42a0b
-- title:
--   Route query patterns through a bounded buffer or streaming drain
-- statement:
--   Given the original query pattern length, an admissible maximum buffer length in register 7, and a bounded destination slice, the RAM first classifies the pattern. If it is longer than the cutoff it consumes the pattern from the input tape without writing it into heap memory. Otherwise it copies the pattern into the slice. Both branches consume exactly the pattern, preserve unrelated memory, and have a linear exact instruction bound.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Query input and bounded-space handling for the fixed-scale index.

import Definitions.hex_d2.hex_25.Def_DynApproxIdx_Main_NativeRawPatternInput
import Definitions.hex_fd.hex_41.Def_DynApproxIdx_Main_NativeDrainPatternInput

namespace DynApproxIdx.Main.NativeBoundedPatternBuffer
open RangeTree.RAM
open RangeTree.RAM.Expr (reg)
open NativeNumericFormation (wordsAt)

/-- Register 7 holds the maximum pattern length worth buffering. Register 58 records
whether the pattern is longer than that cutoff. -/
def gate := Cmd.ifLt (reg 7) (reg 0) (.set 58 1) (.set 58 0)
def route := Cmd.ifLt 0 (reg 58) NativeDrainPatternInput.program NativeRawPatternInput.program
def program := Cmd.seq gate route
def scratch : List ℕ := [0,7,58,61,62,64,65]

structure Input (R base cutoff : ℕ) (P tail : List ℕ) (s : NatState) : Prop where
  registers : 64<R ∧ 128≤base ∧ base+P.length<R ∧ cutoff<R
  length : s.mem 0=P.length
  threshold : s.mem 7=cutoff
  buffer : s.mem 16=base
  dataIn : s.input=P++tail
  letters : ∀j∈P,j<R

/-- The two branches consume the pattern exactly once. Long patterns are drained without
occupying the buffer; short patterns are copied into the supplied bounded slice. -/
def Spec : Prop :=
  (∀ (R base cutoff : ℕ) (P tail : List ℕ) (s : NatState), Input R base cutoff P tail s →
    (cutoff<P.length → ∃d, BEval R program s (3*P.length+5) d ∧ d.mem 58=1 ∧
      d.input=tail ∧ d.output=s.output ∧
      ∀j,j∉scratch → d.mem j=s.mem j) ∧
    (P.length≤cutoff → ∃d, BEval R program s (4*P.length+5) d ∧ d.mem 58=0 ∧
      wordsAt d.mem base P ∧ d.input=tail ∧ d.output=s.output ∧
      ∀j,j≠58 → j≠61 → j≠62 → (j<base ∨ base+P.length≤j) → d.mem j=s.mem j)) ∧
  program.room
end DynApproxIdx.Main.NativeBoundedPatternBuffer


