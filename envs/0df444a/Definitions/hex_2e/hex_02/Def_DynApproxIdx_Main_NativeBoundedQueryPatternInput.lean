-- Prove2me | Definitions.hex_2e.hex_02.Def_DynApproxIdx_Main_NativeBoundedQueryPatternInput
-- name    : DynApproxIdx_Main_NativeBoundedQueryPatternInput
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-13T16:35:54.056247+00:00
-- url     : https://prove2.me/theorems/2e026475-1b37-5f8a-aeea-50b63effdee4
-- title:
--   Compute the query cutoff and stream or buffer the pattern
-- statement:
--   For a query with its encoded kind, text length, and k already in registers, the RAM computes the query-kind cutoff and streams the pattern through the bounded-buffer parser. Hamming patterns are buffered only up to the text length; edit patterns only up to text length plus k. Oversized patterns are drained without a pattern-sized heap range. The input contract requires a destination range only on the short branch.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Query-mode decoding and bounded query input for the fixed-scale index.

import Definitions.hex_fe.hex_52.Def_DynApproxIdx_Main_NativeBoundedPatternStream
import Definitions.hex_63.hex_06.Def_DynApproxIdx_Main_NativeQueryPatternCutoff

namespace DynApproxIdx.Main.NativeBoundedQueryPatternInput
open RangeTree.RAM
open DynApproxIdx.Main.NativeBoundedPatternStream
open DynApproxIdx.Main.NativeQueryPatternCutoff
open NativeNumericFormation (wordsAt)

def cutoff (κ : QKind) (n k : ℕ) := if ShortWindow.canEdit κ then n+k else n
def program := Cmd.seq NativeQueryPatternCutoff.program NativeBoundedPatternBuffer.program
def scratch := 7 :: NativeBoundedPatternBuffer.scratch

structure Input (R base n k : ℕ) (κ : QKind) (P tail : List ℕ) (s : NatState) : Prop where
  bounds : 64<R ∧ 128≤base ∧ n<R ∧ k<R ∧ P.length<R ∧ cutoff κ n k<R
  encoded : s.mem 0=P.length ∧ s.mem 4=2+κ.code ∧ s.mem 5=n ∧ s.mem 6=k ∧ s.mem 16=base
  dataIn : s.input=P++tail
  letters : ∀j∈P,j<R
  buffer : P.length≤cutoff κ n k → base+P.length<R

def Spec : Prop :=
  (∀ (R base n k : ℕ) (κ : QKind) (P tail : List ℕ) (s : NatState), Input R base n k κ P tail s →
    (cutoff κ n k<P.length → ∃d, BEval R program s (3*P.length+7) d ∧ d.mem 58=1 ∧
      d.input=tail ∧ d.output=s.output ∧ ∀j,j∉scratch → d.mem j=s.mem j) ∧
    (P.length≤cutoff κ n k → ∃d, BEval R program s (4*P.length+7) d ∧
      d.mem 58=0 ∧ wordsAt d.mem base P ∧ d.input=tail ∧ d.output=s.output ∧
      ∀j,j≠7 → j≠58 → j≠61 → j≠62 → (j<base ∨ base+P.length≤j) → d.mem j=s.mem j)) ∧ program.room
end DynApproxIdx.Main.NativeBoundedQueryPatternInput


