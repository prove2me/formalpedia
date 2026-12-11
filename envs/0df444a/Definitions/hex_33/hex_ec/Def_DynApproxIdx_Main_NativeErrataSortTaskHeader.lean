-- Prove2me | Definitions.hex_33.hex_ec.Def_DynApproxIdx_Main_NativeErrataSortTaskHeader
-- name    : DynApproxIdx_Main_NativeErrataSortTaskHeader
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T20:39:21.153033+00:00
-- url     : https://prove2.me/theorems/33ecc067-6b46-5c92-a4ef-37896c25bcf0
-- title:
--   Initialize the native sorter and terminal installer from a stack task
-- statement:
--   Reads the actual task reference table and count and the caller’s arena pointers, and writes the two checked sorting headers.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_54.hex_68.Def_DynApproxIdx_Main_NativeErrataLeafTask
import Definitions.hex_ab.hex_67.Def_DynApproxIdx_Main_NativeStableTerminalOffset

namespace DynApproxIdx.Main.NativeErrataSortTaskHeader
open RangeTree.RAM NativeNumericFormation
open RangeTree.RAM.Expr (reg)
open NativeSortAndInstallTerminal (Parameters)

def parameters : List ℕ := [55,56,57,58,54]
def arenas : List ℕ := [6,53]
def sorting : List ℕ := [51,53,52]
def terminal : List ℕ := [56,54,55,57,58,52,62]
def switch := cmds [.set 62 (reg 63),.set 63 (reg 6)]
def recover := Cmd.set 63 (reg 62)
def program := Cmd.seq (NativeErrataCallFrame.restore 25 parameters)
  (.seq (NativeErrataCallFrame.restore 32 arenas) (.seq switch
    (.seq (NativeErrataCallFrame.save 13 sorting) (.seq (NativeErrataCallFrame.save 18 terminal) recover))))

def Spec : Prop :=
  (∀ (R frame g src dst n : ℕ) (a : Parameters) (s : NatState),
    128 ≤ frame → frame+34 < R → 128 ≤ g → g+25 < R →
    s.mem 63=frame → s.mem 51=src → s.mem 52=n → src < R → dst < R → n < R →
    (∀ v∈NativeErrataLeafTask.header a,v < R) →
    wordsAt s.mem (frame+25) (NativeErrataLeafTask.header a) → wordsAt s.mem (frame+32) [g,dst] →
    ∃ d,BEval R program s 20 d ∧ d.mem 63=frame ∧ d.mem 6=g ∧
      wordsAt d.mem (g+13) [src,dst,n] ∧ wordsAt d.mem (g+18) (a.header n++[frame]) ∧
      d.input=s.input ∧ d.output=s.output ∧
      ∀ j,128 ≤ j → (j < g+13 ∨ g+16 ≤ j) → (j < g+18 ∨ g+25 ≤ j) → d.mem j=s.mem j) ∧ program.room
end DynApproxIdx.Main.NativeErrataSortTaskHeader


