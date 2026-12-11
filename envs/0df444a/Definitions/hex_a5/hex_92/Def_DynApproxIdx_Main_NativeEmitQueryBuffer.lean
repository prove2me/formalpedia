-- Prove2me | Definitions.hex_a5.hex_92.Def_DynApproxIdx_Main_NativeEmitQueryBuffer
-- name    : DynApproxIdx_Main_NativeEmitQueryBuffer
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T22:50:19.562476+00:00
-- url     : https://prove2.me/theorems/a59282e4-c46a-5187-a2aa-a6bfed50a0ef
-- title:
--   Emit all buffered starts or just the first from the physical query buffer
-- statement:
--   The native output loop reads the actual answer entries in order. A one-occurrence query clamps the physical output count to one, and an empty buffer emits nothing.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_65.hex_ba.Def_DynApproxIdx_Main_NativeApproximateWindow

namespace DynApproxIdx.Main.NativeEmitQueryBuffer
open RangeTree.RAM
open RangeTree.RAM.Expr (reg)
open NativeNumericFormation (wordsAt)

def element := Expr.load (reg 37+40+reg 7)
def step := Cmd.seq (.write element) (.set 7 (reg 7+1))
def loop := Cmd.whileLt (reg 7) (reg 6) step
def clamp (all : Bool) := if all then Cmd.skip else Cmd.ifLt 1 (reg 6) (.set 6 1) .skip
def program (all : Bool) := Cmd.seq (.set 7 0) (.seq (clamp all) loop)
def chosen (all : Bool) (out : List ℕ) := if all then out else out.take 1

structure Input (R q : ℕ) (out : List ℕ) (s : NatState) : Prop where
  low : 128 ≤ q
  cap : q+40+out.length<R
  buffer : NativeApproximateWindow.buffer s.mem (q+40) out
  ptr : s.mem 37=q
  count : s.mem 6=out.length
  small : ∀j∈out,j < R

def Spec : Prop :=
  (∀ (R q : ℕ) (out : List ℕ) (all : Bool) (s : NatState),Input R q out s →
    ∃ (cost : ℕ) (d : NatState),cost≤3*(chosen all out).length+4 ∧ BEval R (program all) s cost d ∧
      d.input=s.input ∧ d.output=s.output++chosen all out ∧ ∀j,j≠6 → j≠7 → d.mem j=s.mem j) ∧
  ∀all,(program all).room
end DynApproxIdx.Main.NativeEmitQueryBuffer


