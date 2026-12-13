-- Prove2me | Definitions.hex_a0.hex_ef.Def_DynApproxIdx_Main_NativeStreamingFallbackQueryInput
-- name    : DynApproxIdx_Main_NativeStreamingFallbackQueryInput
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-13T17:00:09.563223+00:00
-- url     : https://prove2.me/theorems/a0ef2ebb-519c-5b80-b40d-a228a2144a44
-- title:
--   Bounded streaming input for fallback approximate queries
-- statement:
--   The fallback query ingress restores the frame controls, computes the Hamming or edit pattern cutoff, and consumes the query. Patterns longer than the relevant text-length bound are drained without reserving a pattern-sized heap buffer; potentially matching patterns are copied into the bounded buffer. The command preserves the input/output contract and reports which branch was taken.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Theorem 1.1 word-RAM query input interface; streaming parser construction.

import Definitions.hex_0d.hex_2b.Def_DynApproxIdx_Main_NativeFallbackQueryInput
import Definitions.hex_2e.hex_02.Def_DynApproxIdx_Main_NativeBoundedQueryPatternInput

namespace DynApproxIdx.Main.NativeStreamingFallbackQueryInput
open RangeTree.RAM
open RangeTree.RAM.Expr (reg)
open NativeNumericFormation (wordsAt)
open NativeRawSearch (Args)

def cutoff (κ : QKind) (n k : ℕ) := if ShortWindow.canEdit κ then n+k else n
def program (frame : ℕ) := Cmd.seq (NativeFallbackQueryInput.bind frame)
  (Cmd.seq NativeQueryPatternCutoff.program
    NativeBoundedPatternBuffer.program)

structure Input (R frame a b tmp root inv k n : ℕ) (κ : QKind) (P tail : List ℕ) (s : NatState) : Prop where
  frameBounds : 128 ≤ frame ∧ frame+5<R
  bufferBase : 128 ≤ a
  config : wordsAt s.mem frame [a,b,tmp,root,inv]
  encoded : s.mem 0=P.length ∧ s.mem 4=2+κ.code ∧ s.mem 5=n ∧ s.mem 6=k
  values : ∀j∈[a,b,tmp,root,inv,k,n],j<R
  dataIn : s.input=P++tail
  letters : ∀j∈P,j<R
  boundedBuffer : P.length≤cutoff κ n k → a+P.length<R
  sizeBound : P.length<R ∧ cutoff κ n k<R

def Spec : Prop :=
  (∀ (R frame a b tmp root inv k n : ℕ) (κ : QKind) (P tail : List ℕ) (s : NatState),
    Input R frame a b tmp root inv k n κ P tail s →
    ∃t d, t≤4*P.length+13 ∧ BEval R (program frame) s t d ∧
      ((cutoff κ n k<P.length ∧ d.mem 58=1) ∨
       (P.length≤cutoff κ n k ∧ d.mem 58=0 ∧ wordsAt d.mem a P)) ∧
      d.input=tail ∧ d.output=s.output) ∧
    ∀frame,(program frame).room
end DynApproxIdx.Main.NativeStreamingFallbackQueryInput


