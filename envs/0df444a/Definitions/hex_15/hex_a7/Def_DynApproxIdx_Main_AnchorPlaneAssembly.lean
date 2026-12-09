-- Prove2me | Definitions.hex_15.hex_a7.Def_DynApproxIdx_Main_AnchorPlaneAssembly
-- name    : DynApproxIdx_Main_AnchorPlaneAssembly
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-09T21:43:30.991611+00:00
-- url     : https://prove2.me/theorems/15a7a16b-1684-573c-8619-24aec52bcc54
-- title:
--   Physical construction of an entire fixed-scale dictionary point plane and deletion spans
-- statement:
--   A native loop visits the dictionary’s stable block ordinals. It directly reads both physical posting arrays, records the point-span bounds for that anchor, and emits all labeled Cartesian point rows. The resulting plane is exactly the mathematical two-sided plane. It uses time proportional to the number of anchors plus the number of points and preserves all unrelated heap cells and external streams.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Section 8.1 and Fact 8.3, constructing all Cartesian rows of one error-budget plane.

import Definitions.hex_72.hex_a4.Def_DynApproxIdx_Main_AnchorTerminalPostings
namespace DynApproxIdx.Main.AnchorPlaneAssembly
open RangeTree RangeTree.RAM RangeTableArenas AnchorPlaneRows AnchorCartesianRows AnchorTerminalPostings
open RangeTree.RAM.Expr (reg)

/-- Register 37 holds the first per-ID pair of axis banks, 38 the separate
span table, 39 the ordinal limit and 63 the current block-local ordinal.
The range-tree table handle is kept in 58. -/
def span (base table id part:ℕ):=cell base table (128+2*id+part)
def spanPtr (part:ℕ):=physical (reg 38) (128+2*reg 63+.lit part)
def plan := cmds [
  .set 49 (reg 37+2*reg 63),.set 45 (.load (physical (reg 49) 127)),.set 46 (.load (physical (reg 49+1) 127)),
  .set 53 (reg 63),.store (spanPtr 0) (reg 4),.store (spanPtr 1) (reg 45*reg 46)]
def emitID := cmds [plan,AnchorCartesianRows.append,incr 63]
def assemble:=Cmd.seq (.set 63 0) (.whileLt (reg 63) (reg 39) emitID)
def directories (base table:ℕ) (s:NatState) (ids:ℕ) (A B:ℕ→List ℕ):Prop :=
  ∀ i < ids,s.mem (span base table i 0)=(TerminalPairs.points (List.range i) A B).length ∧
    s.mem (span base table i 1)=(A i).length*(B i).length
end DynApproxIdx.Main.AnchorPlaneAssembly


