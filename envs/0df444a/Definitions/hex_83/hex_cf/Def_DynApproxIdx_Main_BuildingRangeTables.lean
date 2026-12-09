-- Prove2me | Definitions.hex_83.hex_cf.Def_DynApproxIdx_Main_BuildingRangeTables
-- name    : DynApproxIdx_Main_BuildingRangeTables
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-09T21:14:14.56855+00:00
-- url     : https://prove2.me/theorems/83cf6c7d-4382-5bfa-918c-3b108080681c
-- title:
--   In-memory initialization of the two-sided dictionary's range planes
-- statement:
--   A single native subroutine sorts the generated point columns and constructs the entire deletion-ready tree for the selected table. It preserves the caller’s input, output and every other table. A uniform instruction bound is a constant times one plus the number of points times one plus the logarithmic height.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Section 8.1 and Fact 8.3, preprocessing the independent rectangle-reporting planes.

import Definitions.hex_68.hex_f4.Def_DynApproxIdx_Main_RadixRangeTree
import Definitions.hex_a0.hex_0a.Def_DynApproxIdx_Main_RangeTableArenas
namespace DynApproxIdx.Main.BuildingRangeTables
open RangeTree RangeTree.RAM RangeTableArenas
open RangeTree.RAM.Expr (reg)

/-- A plane is built directly from generated points. Rows have stable
identifiers given by insertion order, and register 4 carries the final size. -/
def Columns (m:ℕ→ℕ) (pts:Points) := m 4=pts.length ∧ ∀j<pts.length,
  m (addr 0 0 0 j)=(point pts j).1 ∧ m (addr 1 0 0 j)=(point pts j).2.1 ∧ m (addr 7 0 0 j)=j

/-- Append register coordinates to the current plane without external I/O. -/
def appendPoint := cmds [setTable 0 0 0 (reg 4) (reg 51),setTable 1 0 0 (reg 4) (reg 52),
  setTable 7 0 0 (reg 4) (reg 4),incr 4]
/-- The sorting and level construction phases use the generated arrays directly. -/
def prepare := cmds [.set 5 (reg 4),sortX,ySetup,buildRadixLevels]

def silent : Cmd → Bool
  | .read _ | .write _ => false
  | .seq x y | .ifLt _ _ x y => silent x && silent y
  | .whileLt _ _ x => silent x
  | _ => true

def transcripts (s:NatState) (input output:List ℕ) : NatState := {s with input,output}
end DynApproxIdx.Main.BuildingRangeTables


