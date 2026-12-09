-- Prove2me | Definitions.hex_44.hex_2b.Def_DynApproxIdx_Main_NativeTerminalBisect
-- name    : DynApproxIdx_Main_NativeTerminalBisect
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-09T21:47:00.175304+00:00
-- url     : https://prove2.me/theorems/442b5bd4-3aae-5577-8adb-acf739c0251c
-- title:
--   Native comparator-driven search of immutable terminal catalogs
-- statement:
--   A native loop searches any requested subinterval of an immutable catalog with a supplied word-RAM comparison. Its result equals the terminal-prefix seek function. It never probes an out-of-range entry, uses logarithmically many probes, preserves selected caller data and external streams, and links at an arbitrary program counter.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Section 8.1, binary searches for the two endpoints of a terminal prefix range.

import Definitions.hex_7e.hex_6f.Def_DynApproxIdx_Main_TerminalPrefixSearch
import Definitions.hex_00.hex_89.Def_DynApproxIdx_Main_CommandLink
namespace DynApproxIdx.Main.NativeTerminalBisect
open RangeTree.RAM
open RangeTree.RAM.Expr (reg)
def upper := cmds [.set 60 (reg 62+1),.set 61 (reg 61-reg 63-1)]
def choose := Cmd.ifLt 0 (reg 22) (.set 61 (reg 63)) upper
def step (compare:Cmd):=cmds [.set 63 (reg 61/2),.set 62 (reg 60+reg 63),compare,choose]
def seek (compare:Cmd):=Cmd.whileLt 0 (reg 61) (step compare)
def untouchedRegister (i:ℕ):=i≠60 ∧ i≠61 ∧ i≠62 ∧ i≠63
/-- Invariant of the physical comparison callback. It may keep arbitrary
query descriptors and scratch memory in the rest of the machine. -/
def Stable (I:NatState→Prop):Prop:=∀s,I s → ∀r,60 ≤ r → r ≤ 63 → ∀x,I (s.put r x)
def Comparator (R bound size:ℕ) (I:NatState→Prop) (hold:ℕ→Prop) (test:ℕ→Bool) (compare:Cmd):Prop:=
  ∀s,I s → s.mem 62<size → ∃n t,BEval R compare s n t ∧ n ≤ bound ∧ I t ∧
    t.mem 22=(if test (s.mem 62) then 1 else 0) ∧ (∀j,60 ≤ j → j ≤ 63 → t.mem j=s.mem j) ∧
    t.input=s.input ∧ t.output=s.output ∧ ∀j,hold j → t.mem j=s.mem j
end DynApproxIdx.Main.NativeTerminalBisect


