-- Prove2me | Definitions.hex_a4.hex_c8.Def_DynApproxIdx_Main_NativeLexPrefixBisect
-- name    : DynApproxIdx_Main_NativeLexPrefixBisect
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T17:36:36.487333+00:00
-- url     : https://prove2.me/theorems/a4c8fd1f-6cb3-5d13-952c-065ca3337aba
-- title:
--   Compare a chosen catalog prefix at each binary-search position
-- statement:
--   The native comparison callback reads the candidate by row rank and restores the physical interval cursors around the prefix probe.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_83.hex_e7.Def_DynApproxIdx_Main_NativeLexPrefixOrder
import Definitions.hex_7b.hex_6e.Def_DynApproxIdx_Main_NativeBoundedRegisterBisect

namespace DynApproxIdx.Main.NativeLexPrefixBisect
open RangeTree.RAM
open RangeTree.RAM.Expr (reg)
open NativeLexCatalogOrder (Key Input WorkLayout writes)
open NativeRopePrefix (value put saved)

def prepare := cmds [put 18 (reg 60),put 19 (reg 61),.set 60 (value 16),.set 61 (value 17+reg 62)]
def restore := cmds [.set 60 (value 18),.set 61 (value 19)]
def compare (back : Bool) := Cmd.seq prepare (.seq (NativeLexPrefixOrder.program back) restore)
def program (back : Bool) := NativeTerminalBisect.seek (compare back)

def staged (g left row : ℕ) (s : NatState) : NatState :=
  (((s.put (g+18) (s.mem 60)).put (g+19) (s.mem 61)).put 60 left).put 61 row

def kept (g h q j : ℕ) :=
  saved g h q j ∧ j ∉ writes g ∧ NativeTerminalBisect.untouchedRegister j ∧ j≠g+18 ∧ j≠g+19

def test (back strict : Bool) (x : Key) (ys : List Key) (n i : ℕ) :=
  NativeAnchorKeyCompare.testKey strict ((x.text back).take n) (((ys[i]?).map (Key.text back)).getD [])

structure Layout (back strict : Bool) (σ g h q left table bound depth n allowance : ℕ)
    (name : ParseSymbol→ℕ) (inv : ℕ→ParseSymbol) (x : Key) (ys : List Key) (I : NatState→Prop) : Prop where
  low : 128 ≤ g
  room : g+20 < cap σ
  leftFit : left < cap σ
  rightFit : table+ys.length < cap σ
  keep14 : saved g h q (g+14)
  keep15 : saved g h q (g+15)
  keep18 : saved g h q (g+18)
  keep19 : saved g h q (g+19)
  workReg : saved g h q 6
  rankReg : saved g h q 62
  halfReg : saved g h q 63
  limit : n ≤ (x.text back).length
  frame : ∀ s d,I s → (∀j,kept g h q j → d.mem j=s.mem j) → I d
  globals : ∀ s,I s → s.mem 6=g ∧ s.mem (g+16)=left ∧ s.mem (g+17)=table ∧
    s.mem (g+14)=n ∧ s.mem (g+15)=(if strict then 0 else 1)
  decode : ∀ s,I s → ∀ i y,ys[i]?=some y →
    let d:=staged g left (table+i) s
    Input back (cap σ) g left (table+i) x y d ∧ WorkLayout back σ g h q bound depth name inv x y d ∧
    29+(bound+4)*(x.slices.length+y.slices.length) ≤ allowance

def Oracle : Prop :=
  ∀ (back strict : Bool) (σ g h q left table bound depth n allowance : ℕ)
    (name : ParseSymbol→ℕ) (inv : ℕ→ParseSymbol) (x : Key) (ys : List Key) (I : NatState→Prop),
    Layout back strict σ g h q left table bound depth n allowance name inv x ys I →
    NativeBoundedRegisterBisect.BoundedComparator (cap σ) allowance ys.length I (kept g h q) (test back strict x ys n) (compare back)

def Spec : Prop := Oracle ∧ ∀back,(compare back).room ∧ (program back).room

end DynApproxIdx.Main.NativeLexPrefixBisect


