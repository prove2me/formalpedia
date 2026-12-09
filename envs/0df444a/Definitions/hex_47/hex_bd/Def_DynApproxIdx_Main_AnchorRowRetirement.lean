-- Prove2me | Definitions.hex_47.hex_bd.Def_DynApproxIdx_Main_AnchorRowRetirement
-- name    : DynApproxIdx_Main_AnchorRowRetirement
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-09T21:32:28.734882+00:00
-- url     : https://prove2.me/theorems/47bdc977-978f-5940-ac4a-56aa594db8d1
-- title:
--   Contiguous physical point deletion for one stable anchor in a frozen plane
-- statement:
--   A caller supplies an inclusive lower row and exclusive upper row. The actual program removes precisely the currently live rows in that interval from the chosen prepared range plane. Its cost is constant plus the number of deleted rows times the squared plane height. It preserves outside tables, all immutable anchor identifiers and caller I/O.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Section 8.1 and Fact 8.3, retirement of the Cartesian products assigned to a frozen anchor.

import Definitions.hex_fa.hex_46.Def_DynApproxIdx_Main_AnchorCartesianRows
import Definitions.hex_92.hex_c8.Def_DynApproxIdx_Main_AnchorPlaneOperations
namespace DynApproxIdx.Main.AnchorRowRetirement
open RangeTree RangeTree.RAM RangeTableArenas AnchorPlaneOperations
open RangeTree.RAM.Expr (reg)

/-- Registers 60 and 61 delimit the contiguous point rows belonging to one
stable anchor in this plane. The upper endpoint is exclusive. -/
def body:=cmds [.set 50 (reg 60),AnchorPlaneOperations.erase,incr 60]
def retire:=Cmd.whileLt (reg 60) (reg 61) body
end DynApproxIdx.Main.AnchorRowRetirement


