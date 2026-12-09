-- Prove2me | Definitions.hex_fa.hex_46.Def_DynApproxIdx_Main_AnchorCartesianRows
-- name    : DynApproxIdx_Main_AnchorCartesianRows
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-09T21:30:01.341398+00:00
-- url     : https://prove2.me/theorems/fa4652e3-ad48-57a9-ac2d-9bb781b80fdc
-- title:
--   Row-major construction of fixed-scale dictionary error-budget planes
-- statement:
--   From two stored arrays of ranked terminal coordinates, append exactly the Cartesian product labeled with the original anchor identifier to the prepared columns. The procedure takes constant time per pair, including when either axis is empty. Outside the four designated registers and the newly appended rows, the entire physical heap is unchanged. The returned count also gives a contiguous interval for eventual tombstoning.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Section 8.1, the Cartesian products of the two one-sided terminal sets.

import Definitions.hex_75.hex_ab.Def_DynApproxIdx_Main_AnchorPlaneRows
import Definitions.hex_1d.hex_ad.Def_DynApproxIdx_Main_TwoSidedTerminals
namespace DynApproxIdx.Main.AnchorCartesianRows
open RangeTree RangeTree.RAM RangeTableArenas AnchorPlaneRows TerminalPairs
open RangeTree.RAM.Expr (reg)

/-- The two input arrays occupy adjacent table numbers. Table selection and
both array lengths are stored outside the registers used by row insertion. -/
def axis (base bank j:ℕ):=cell base bank (128+j)
def axisAddress (right:Bool) (j:Expr) : Expr :=
  (reg 59+128)+.bin .pair (if right then reg 49+1 else reg 49) (128+j)
def step := cmds [
  .set 51 (.load (axisAddress false (reg 47/reg 46))),
  .set 52 (.load (axisAddress true (reg 47%reg 46))),
  writeRow,incr 47]
def loop := Cmd.whileLt (reg 47) (reg 45*reg 46) step
def append := Cmd.seq (.set 47 0) loop
def batch (xs ys:List ℕ) (id:ℕ):List Point :=
  xs.flatMap fun x=>ys.map fun y=>(x,y,id)
def Sources (base bank:ℕ) (s:NatState) (xs ys:List ℕ) :=
  (∀j (h:j<xs.length),s.mem (axis base bank j)=xs[j]) ∧
  (∀j (h:j<ys.length),s.mem (axis base (bank+1) j)=ys[j])
def Writes (base bank start n i:ℕ) :=
  ∃j,start ≤ j ∧ j<start+n ∧ (i=column base bank 0 j ∨ i=column base bank 1 j ∨
    i=column base bank 7 j ∨ i=identifier base bank j)
end DynApproxIdx.Main.AnchorCartesianRows


