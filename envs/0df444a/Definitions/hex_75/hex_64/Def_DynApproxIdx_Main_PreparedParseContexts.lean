-- Prove2me | Definitions.hex_75.hex_64.Def_DynApproxIdx_Main_PreparedParseContexts
-- name    : DynApproxIdx_Main_PreparedParseContexts
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-09T21:26:50.61552+00:00
-- url     : https://prove2.me/theorems/7564e20a-1ef6-5a77-96cf-2a2ec14e5add
-- title:
--   Prefix and suffix reads from a physically repaired persistent parse row
-- statement:
--   A repaired physical source root and its shared eighteen-word companion support retained prefix or suffix reads. Leaf names must decode to their original parse symbols and agree on raw size and side. The empty root returns the empty descriptor.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Sections 5, 7 and 9. Indexed fragment restriction and bounded anchor retrieval.

import Definitions.hex_73.hex_7c.Def_DynApproxIdx_Main_NativeContextRead
import Definitions.hex_ee.hex_d0.Def_DynApproxIdx_Main_NativeMeasuredSplice

namespace DynApproxIdx.Main.PreparedParseContexts
open SignatureArena NativeMeasuredSplice NativeCompanionReplay NativeContextRead RangeTree.RAM
open RangeTree.RAM.Expr (reg)

def faithful (op : FragmentPass) (decoder : ℕ→ParseSymbol) (name : ParseSymbol→ℕ) : Bin→Prop
  | .tip k id=>let row:=MeasuredSpliceCompanion.decode k
    name (decoder id)=id ∧ row.1*row.2=(decoder id).spell.length ∧
      (NativeOrderedLookup.parts k).1-1=NativeParseInfo.flag op (decoder id)
  | .fork _ a b=>faithful op decoder name a ∧ faithful op decoder name b

def setup := Cmd.seq (.set 36 (reg 57)) (.seq (.set 37 (reg 60)) (.seq (.set 38 (reg 54)) (.seq (.set 39 (reg 61)) (.set 40 0))))
def program (op : FragmentPass) (rev : Bool) := Cmd.seq setup (.ifLt 0 (reg 38) (NativeContextRead.program (NativeParseInfo.kind op) rev) (.set 39 0))
def symbols (decoder : ℕ→ParseSymbol) (x : OrderedNameTable.Table) := (x.map (fun t=>word decoder (SignatureArena.encode t))).getD []
def elapsed (x : OrderedNameTable.Table) := (x.map (fun t=>48*(NativeContextRead.height (SignatureArena.encode t)+1)+7)).getD 7
def disturbed (q j : ℕ) := j∈NativeContextRead.scratch ∨ j=36 ∨ j=37 ∨ q+10 ≤ j ∧ j<q+19

end DynApproxIdx.Main.PreparedParseContexts


