-- Prove2me | Definitions.hex_72.hex_a4.Def_DynApproxIdx_Main_AnchorTerminalPostings
-- name    : DynApproxIdx_Main_AnchorTerminalPostings
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-09T21:38:11.200463+00:00
-- url     : https://prove2.me/theorems/72a42984-fc99-5a09-8dc0-6e0208c7eea9
-- title:
--   Physical terminal postings from an immutable errata catalog
-- statement:
--   Scanning the flattened immutable dictionary once builds all per-anchor terminal-coordinate arrays in order, even when an identifier occurs in several catalogs. Each list equals the formal one-sided positions function used in the two-sided error-budget index. The routine uses seven bounded commands per entry and preserves the source and all unrelated heap cells.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Section 8.1, the immutable per-budget terminal coordinates in the two-sided dictionary.

import Definitions.hex_fa.hex_46.Def_DynApproxIdx_Main_AnchorCartesianRows
import Definitions.hex_52.hex_93.Def_DynApproxIdx_Main_IndexedErrataCoordinates
namespace DynApproxIdx.Main.AnchorTerminalPostings
open RangeTree.RAM RangeTableArenas AnchorCartesianRows
open RangeTree.RAM.Expr (reg)
def handle (origin id side:ℕ):=origin+2*id+side
def countCell (base table:ℕ):=cell base table 127
def prefixLists (base origin side domain:ℕ) (s:NatState) (ids:ℕ→List ℕ):Prop :=
  ∀id<domain,s.mem (countCell base (handle origin id side))=(ids id).length ∧
    ∀j (hj:j<(ids id).length),s.mem (axis base (handle origin id side) j)=(ids id)[j]
def physical (bank offset:Expr):Expr:=(reg 59+128)+.bin .pair bank offset
def countPtr :=physical (reg 44) 127
def entryPtr :=physical (reg 44) (128+reg 43)
/-- A dictionary emits immutable catalog entries in linear order. Register 42
is the coordinate, 41 the stable identifier, 49 the first axis handle, and 40
selects the left or right coordinate table. -/
def push := cmds [.set 44 (reg 49+2*reg 41+reg 40),.set 43 (.load countPtr),
  .store entryPtr (reg 42),.store countPtr (reg 43+1)]
def extended (p:ℕ→List ℕ) (id val:ℕ):ℕ→List ℕ :=Function.update p id (p id++[val])
def emitted (base origin side id val:ℕ) (p:ℕ→List ℕ) (s:NatState):NatState :=
  let tab:=handle origin id side
  let n:=(p id).length
  (((s.put 44 tab).put 43 n).put (axis base tab n) val).put (countCell base tab) (n+1)
def ingestRow:=cmds [.set 41 (.load (physical (reg 38) (128+reg 42))),incr 42,push]
def ingest:=Cmd.seq (.set 42 0) (.whileLt (reg 42) (reg 39) ingestRow)
def catalog (s:NatState) (base input:ℕ) (xs:List ℕ):=∀j (hj:j<xs.length),s.mem (axis base input j)=xs[j]
def outside (base origin side domain j:ℕ):=∀i<domain,j≠countCell base (handle origin i side) ∧ ∀a,j≠axis base (handle origin i side) a
end DynApproxIdx.Main.AnchorTerminalPostings


