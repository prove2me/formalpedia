-- Prove2me | Definitions.hex_4a.hex_c4.Def_DynApproxIdx_Main_NativeCopySeparatedPattern
-- name    : DynApproxIdx_Main_NativeCopySeparatedPattern
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-14T14:56:01.2624+00:00
-- url     : https://prove2.me/theorems/4ac47a68-546e-540b-80df-37f472d3b756
-- title:
--   Copying a consumed query pattern across separated memory regions
-- statement:
--   After header exchange the command retrieves the indexed arena size from the backup and copies the pattern of length m to the active raw pattern buffer. It restores the query registers after $3m+9$ evaluation steps and preserves the protected memory.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale word-RAM construction for Sections 3 and 9 and Appendix B.

import Definitions.hex_0a.hex_2c.Def_DynApproxIdx_Main_NativeRawHeaderSwap
import Definitions.hex_23.hex_1f.Def_DynApproxIdx_Main_NativeRetainIngressPattern

namespace DynApproxIdx.Main.NativeCopySeparatedPattern
open RangeTree.RAM
open FixedScaleController (header)
open NativeQueryInputHeader (lengthCell tagCell)
open NativeNumericFormation (wordsAt)
open NativeBindQueryIngress (raw)
open NativeRawHeaderSwap (base)

/-- The saved indexed arena is now in the second word of the exchanged
header. The active fallback frame gives the destination in the raw bank. -/
def height := Expr.load (.lit (header+5))
def savedArena := Expr.load (161+5*height)
def source := 75*((113+2*height)*savedArena)
def target := Expr.load (.lit 141)
def count := Expr.load (.lit lengthCell)
def bind := Cmd.seq (.set 8 source) (.seq (.set 9 count) (.set 60 target))
def program := Cmd.seq bind (.seq NativeCopyCatalogReferences.program NativeQueryInputHeader.restore)

structure Input (R U H dst n k tag : ℕ) (pat : List ℕ) (s : NatState) : Prop where
  range : 256 ≤ U ∧ raw U H+pat.length ≤ dst ∧ dst+pat.length<R
  layout : s.mem (header+5)=H ∧ s.mem (base H+1)=U ∧ s.mem 141=dst
  fields : s.mem header=k ∧ s.mem (header+3)=n ∧ s.mem lengthCell=pat.length ∧ s.mem tagCell=tag
  fits : n<R ∧ k<R ∧ tag<R ∧ ∀j∈pat,j<R
  rawWords : wordsAt s.mem (raw U H) pat

def Spec : Prop :=
  (∀ (R U H dst n k tag : ℕ) (pat : List ℕ) (s : NatState), Input R U H dst n k tag pat s →
    ∃ d,BEval R program s (3*pat.length+9) d ∧ wordsAt d.mem dst pat ∧
      d.mem 0=pat.length ∧ d.mem 4=tag ∧ d.mem 5=n ∧ d.mem 6=k ∧
      d.input=s.input ∧ d.output=s.output ∧
      ∀j,128 ≤ j → (j < dst ∨ dst+pat.length ≤ j) → d.mem j=s.mem j) ∧ program.room
end DynApproxIdx.Main.NativeCopySeparatedPattern


