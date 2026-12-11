-- Prove2me | Definitions.hex_0d.hex_2b.Def_DynApproxIdx_Main_NativeFallbackQueryInput
-- name    : DynApproxIdx_Main_NativeFallbackQueryInput
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T22:50:28.651797+00:00
-- url     : https://prove2.me/theorems/0d2b26f2-0a7d-5b1b-9356-84a98b15c3dc
-- title:
--   Read and decode an exact fallback query from the physical residual input
-- statement:
--   The native program loads the live snapshot and scratch addresses, consumes the actual raw pattern, and decodes the four query kinds.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_d2.hex_25.Def_DynApproxIdx_Main_NativeRawPatternInput
import Definitions.hex_29.hex_3d.Def_DynApproxIdx_Main_NativeSnapshotFallback
import Definitions.hex_f6.hex_c8.Def_DynApproxIdx_Main_NativeErrataCallFrame

namespace DynApproxIdx.Main.NativeFallbackQueryInput
open RangeTree.RAM
open RangeTree.RAM.Expr (reg)
open NativeNumericFormation (wordsAt)
open NativeRawSearch (Args)

def registers : List ℕ := [16,17,37,40,48]
def bind (frame : ℕ) := Cmd.seq (.set 63 (.lit frame)) (NativeErrataCallFrame.restore 0 registers)
def mode := Expr.bin .div (reg 4-2) 2
def report := Expr.bin .mod (reg 4) 2
def decode := cmds [.set 1 (reg 0),.set 2 (reg 5),.set 0 (reg 6),.set 31 mode,.set 4 report]
def program (frame : ℕ) := Cmd.seq (bind frame) (.seq NativeRawPatternInput.program decode)
def scratch : List ℕ := [0,1,2,4,16,17,31,37,40,48,61,62,63]

structure Input (R frame a b tmp root inv k n : ℕ) (κ : QKind) (P tail : List ℕ) (s : NatState) : Prop where
  frameBounds : 128 ≤ frame ∧ frame+5<R
  buffer : 128 ≤ a ∧ a+P.length<R
  config : wordsAt s.mem frame [a,b,tmp,root,inv]
  encoded : s.mem 0=P.length ∧ s.mem 4=2+κ.code ∧ s.mem 5=n ∧ s.mem 6=k
  values : ∀j∈[a,b,tmp,root,inv,k,n],j<R
  dataIn : s.input=P++tail
  letters : ∀j∈P,j<R

def Spec : Prop :=
  (∀ (R frame a b tmp root inv k n : ℕ) (κ : QKind) (P tail : List ℕ) (s : NatState),Input R frame a b tmp root inv k n κ P tail s →
    ∃ d,BEval R (program frame) s (4*P.length+13) d ∧ Args d k P.length n (reportingKind κ) ∧
      d.mem 16=a ∧ d.mem 17=b ∧ d.mem 37=tmp ∧ d.mem 40=root ∧ d.mem 48=inv ∧
      d.mem 31=(if ShortWindow.canEdit κ then 1 else 0) ∧ wordsAt d.mem a P ∧ d.input=tail ∧ d.output=s.output ∧
      ∀j,j∉scratch → (j < a ∨ a+P.length≤j) → d.mem j=s.mem j) ∧ ∀frame,(program frame).room
end DynApproxIdx.Main.NativeFallbackQueryInput


