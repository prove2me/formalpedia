-- Prove2me | Definitions.hex_b8.hex_fd.Def_DynApproxIdx_Main_OraclePivot
-- name    : DynApproxIdx_Main_OraclePivot
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-09T14:54:41.482351+00:00
-- url     : https://prove2.me/theorems/b8fdb0c2-1eb5-50a4-9b01-47341038979e
-- title:
--   Native binary search for a monotone endpoint on the oracle word RAM
-- statement:
--   A 15-instruction embedded word-RAM block finds the least endpoint reaching the threshold on a closed range of endpoints. With q oracle calls it takes exactly 12q+3 steps; q is at most the ceiling of the binary logarithm of the number of endpoints. It appends the precise sequence of valid oracle requests, returns the answer in both bound registers, leaves the input empty and preserves the coin cursor, constant registers and memory beyond its scratch registers.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Section 6.1, binary search for an interval split in balanced monotone range decomposition, Lemma 6.1.

import Definitions.hex_db.hex_e1.Def_DynApproxIdx_Main_Oracle
namespace DynApproxIdx.Main
open DynBrooks

/-- Linked binary search for the first endpoint whose weight reaches register 5.
Registers 0,1 contain zero and one, 2 the interval start and 3,4 the closed search range.
Registers 6,7,8 are scratch. -/
def pivotCode (base done : ℕ) : Program :=
  [.sub 7 3 4,.bltz 7 (base+3),.jmp done,.add 6 3 4,.shr 6 6 1,
   .write 1,.write 2,.write 6,.read 8,.sub 7 8 5,.bltz 7 (base+13),
   .add 4 6 0,.jmp base,.add 3 6 1,.jmp base]

end DynApproxIdx.Main


