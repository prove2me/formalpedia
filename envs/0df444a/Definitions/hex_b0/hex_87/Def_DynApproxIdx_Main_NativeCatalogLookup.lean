-- Prove2me | Definitions.hex_b0.hex_87.Def_DynApproxIdx_Main_NativeCatalogLookup
-- name    : DynApproxIdx_Main_NativeCatalogLookup
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T08:10:39.467212+00:00
-- url     : https://prove2.me/theorems/b087e3f2-32ba-5ebd-a32f-0efe5256a3b8
-- title:
--   Row-addressed native searches of immutable slice catalogs
-- statement:
--   A directory stores the address and piece count of every dictionary key. Starting at any subinterval, the machine selects each midpoint row and compares its slice sequence against the fixed pattern. It returns the exact lower or upper prefix endpoint, has a logarithmic bound on the number of row comparisons, preserves the pattern and directory between comparisons, and links to the bit-vector RAM.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Section 8.1 and Appendix B, reading a pair of components of the edited keys in the errata dictionaries.

import Definitions.hex_a1.hex_02.Def_DynApproxIdx_Main_CatalogComparisonTrace
namespace DynApproxIdx.Main.NativeCatalogLookup
open RangeTree.RAM NativeRopePrefix NativeCatalogSlice
open RangeTree.RAM.Expr (reg)
structure Row where
  base:ℕ
  parts:List Slice
def rowAddress (j:ℕ):Expr:=value 12+2*reg 62+.lit j
def loadKey:=cmds [put 2 (.load (rowAddress 0)),put 3 (.load (rowAddress 1))]
def compareRow (back strict:Bool):=Cmd.seq loadKey (NativeRopePrefix.run back strict)
def search (back strict:Bool):=NativeTerminalBisect.seek (compareRow back strict)
def rowWord (back:Bool) (x:Row):=word back x.parts
def depthQuery (strict back:Bool) (p:List Slice) (xs:List Row) :=
  TerminalPrefixSearch.test strict (word back p) (xs.map (rowWord back))
def rowsAt (d:ℕ) (xs:List Row) (m:ℕ→ℕ):Prop:=
  ∀i x,xs[i]?=some x → m (d+2*i+0)=x.base ∧ m (d+2*i+1)=x.parts.length
def untouched (g h q i:ℕ):Prop:=saved g h q i ∧ NativeTerminalBisect.untouchedRegister i
end DynApproxIdx.Main.NativeCatalogLookup


