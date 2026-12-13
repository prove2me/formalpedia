-- Prove2me | Definitions.hex_07.hex_1d.Def_DynApproxIdx_Main_NativeBoundedFallbackQueryInput
-- name    : DynApproxIdx_Main_NativeBoundedFallbackQueryInput
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-13T17:11:10.096602+00:00
-- url     : https://prove2.me/theorems/071d3e10-a2cd-5dfc-9746-647678b63c39
-- title:
--   Bounded fallback query ingress with a streaming oversized branch
-- statement:
--   The fallback query ingress computes a mode-specific maximum pattern length. If the pattern is longer, it sets an oversized flag and drains the input stream without reserving a pattern-sized heap buffer. Otherwise, it runs the established fallback query decoder on a bounded pattern slice and returns the decoded search arguments, control registers, and stored pattern.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Theorem 1.1 word-RAM query input interface; streaming parser construction.

import Definitions.hex_0d.hex_2b.Def_DynApproxIdx_Main_NativeFallbackQueryInput
import Definitions.hex_fd.hex_41.Def_DynApproxIdx_Main_NativeDrainPatternInput
import Definitions.hex_63.hex_06.Def_DynApproxIdx_Main_NativeQueryPatternCutoff

namespace DynApproxIdx.Main.NativeBoundedFallbackQueryInput
open RangeTree.RAM
open RangeTree.RAM.Expr (reg)
open NativeNumericFormation (wordsAt)
open NativeRawSearch (Args)

def cutoff (κ : QKind) (n k : ℕ) := if ShortWindow.canEdit κ then n+k else n
def longRoute := Cmd.seq (.set 58 1) NativeDrainPatternInput.program
def shortRoute (frame : ℕ) := Cmd.seq (.set 58 0) (NativeFallbackQueryInput.program frame)
def route (frame : ℕ) := Cmd.ifLt (reg 7) (reg 0) (longRoute) (shortRoute frame)
def program (frame : ℕ) := Cmd.seq NativeQueryPatternCutoff.program (route frame)
def scratch : List ℕ := 7 :: 58 :: NativeFallbackQueryInput.scratch ++ NativeDrainPatternInput.scratch

structure Input (R frame a b tmp root inv k n : ℕ) (κ : QKind) (P tail : List ℕ) (s : NatState) : Prop where
  frameBounds : 128≤frame ∧ frame+5<R
  bufferBase : 128≤a
  boundedBuffer : a+cutoff κ n k<R
  config : wordsAt s.mem frame [a,b,tmp,root,inv]
  encoded : s.mem 0=P.length ∧ s.mem 4=2+κ.code ∧ s.mem 5=n ∧ s.mem 6=k
  values : ∀j∈[a,b,tmp,root,inv,k,n],j<R
  dataIn : s.input=P++tail
  letters : ∀j∈P,j<R
  sizeBound : P.length<R ∧ cutoff κ n k<R

def Spec : Prop :=
  (∀ (R frame a b tmp root inv k n : ℕ) (κ : QKind) (P tail : List ℕ) (s : NatState),
    Input R frame a b tmp root inv k n κ P tail s →
    ∃t d, t≤4*P.length+17 ∧ BEval R (program frame) s t d ∧
      d.input=tail ∧ d.output=s.output ∧
      ((cutoff κ n k<P.length ∧ d.mem 58=1) ∨
       (P.length≤cutoff κ n k ∧ d.mem 58=0 ∧
        Args d k P.length n (reportingKind κ) ∧
        d.mem 16=a ∧ d.mem 17=b ∧ d.mem 37=tmp ∧ d.mem 40=root ∧ d.mem 48=inv ∧
        d.mem 31=(if ShortWindow.canEdit κ then 1 else 0) ∧ wordsAt d.mem a P ∧
        ∀j,j∉scratch → (j<a ∨ a+P.length≤j) → d.mem j=s.mem j))) ∧
    ∀frame,(program frame).room
end DynApproxIdx.Main.NativeBoundedFallbackQueryInput


