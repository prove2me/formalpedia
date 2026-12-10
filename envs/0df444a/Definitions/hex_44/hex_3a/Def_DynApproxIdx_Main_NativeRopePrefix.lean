-- Prove2me | Definitions.hex_44.hex_3a.Def_DynApproxIdx_Main_NativeRopePrefix
-- name    : DynApproxIdx_Main_NativeRopePrefix
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T07:56:52.516722+00:00
-- url     : https://prove2.me/theorems/443ad974-41a2-5e7c-836e-519a7ac701a9
-- title:
--   Physical cursors for comparing multi-piece catalog keys
-- statement:
--   Select the six-word descriptors by cursor ordinal, compare the unconsumed portions in either direction, and update the two cursors, common length, and stopping flag in twelve persistent RAM words. Each step costs one bounded slice comparison plus at most twelve instructions in the abstract RAM semantics.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Section 8.1 and Appendix B, reading a pair of components of the edited keys in the errata dictionaries.

import Definitions.hex_53.hex_ff.Def_DynApproxIdx_Main_NativeCatalogProbes
namespace DynApproxIdx.Main.NativeRopePrefix
open RangeTree.RAM NativeCatalogSlice NativeCatalogProbes
open RangeTree.RAM.Expr (reg)
/-- The persistent work pointer in register 6 names fixed words. Slot 0
holds the pattern vector, 1 its count, 2 the candidate vector, 3 its count,
4 and 6 the two ordinals, 5 and 7 the two intra-piece offsets, 8 the total
common length, 9 a running flag, 10 the comparison result, and 11 the full
pattern length. Positive-length and empty pieces use the same cursor. -/
def slot (j:ℕ):Expr:=reg 6+.lit j
def value (j:ℕ):Expr:=.load (slot j)
def put (j:ℕ) (e:Expr):Cmd:=.store (slot j) e
def init:=cmds [put 4 0,put 5 0,put 6 0,put 7 0,put 8 0,put 9 1,put 10 0]
def stop (e:Expr):=cmds [put 9 0,put 10 e]
def advance (pos skip len:ℕ):=Cmd.ifLt (reg 23) (NativeAnchorKeyCompare.field len)
  (put skip (value skip+reg 23)) (cmds [put pos (value pos+1),put skip 0])
def selectPair:=cmds [
  .set 26 (value 0+6*value 4),.set 30 (value 2+6*value 6),.set 24 (value 5),.set 25 (value 7)]
def consume:=cmds [put 8 (value 8+reg 23),
  .ifLt (reg 23) (.bin .min (NativeAnchorKeyCompare.field 0) (NativeAnchorKeyCompare.field 1))
    (stop (reg 22)) (cmds [advance 4 5 0,advance 6 7 1])]
def checkPair (back strict:Bool):=Cmd.seq selectPair (.seq (probe back strict) consume)
def saved (g h q j:ℕ):Prop :=
  j∉NativeCatalogProbes.scratch ∧ j∉([24,25,26,30]:List ℕ) ∧
  (j<g ∨ g+12 ≤ j) ∧ (j<h ∨ h+6 ≤ j) ∧ (j<q+10 ∨ q+19 ≤ j)
def iterate (back strict:Bool):=Cmd.ifLt (value 4) (value 1)
  (.ifLt (value 6) (value 3) (checkPair back strict)
    (.ifLt (value 8) (value 11) (stop 0) (stop (.lit (if strict then 0 else 1)))))
  (stop (.lit (if strict then 0 else 1)))
def run (back strict:Bool):=cmds [init,.whileLt 0 (value 9) (iterate back strict),.set 23 (value 8),.set 22 (value 10)]
def word (back:Bool) (xs:List Slice):=xs.flatMap (NativeCatalogSlice.view back)
structure Work where
  mem : ℕ→ℕ
def Stored (g:ℕ) (s:NatState) (w:Work):Prop:=s.mem 6=g ∧ ∀j,j<12 → s.mem (g+j)=w.mem j
def bounded (R:ℕ) (w:Work):Prop:=∀j,j<12 → w.mem j<R
def Work.write (w:Work) (i n:ℕ):Work:=⟨Function.update w.mem i n⟩
def Work.advance (w:Work) (pos skip len d:ℕ):Work:=
  if d<len then w.write skip (w.mem skip+d) else (w.write pos (w.mem pos+1)).write skip 0
def Work.stop (w:Work) (bit:ℕ):Work:=(w.write 9 0).write 10 bit
def Work.next (w:Work) (dx dy d bit:ℕ):Work:=
  let z:=w.write 8 (w.mem 8+d)
  if d < min dx dy then z.stop bit else (z.advance 4 5 dx d).advance 6 7 dy d
def Work.initial (w:Work):Work:=
  ((((((w.write 4 0).write 5 0).write 6 0).write 7 0).write 8 0).write 9 1).write 10 0
end DynApproxIdx.Main.NativeRopePrefix


