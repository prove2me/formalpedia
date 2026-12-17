-- Prove2me | Definitions.hex_e8.hex_94.Def_FbddLow_BinaryBridge
-- name    : FbddLow_BinaryBridge
-- status  : Definition
-- author  : @hao jia
-- created : 2026-12-17T02:00:45.987762+00:00
-- url     : https://prove2.me/theorems/e89468ef-9400-5a34-88e5-7392ae7bd983
-- title:
--   Memoized residue-shift bit trace
-- statement:
--   `memoShiftBitTrace` takes an index `i` and residue `r : Fin p` and produces the Boolean bit stream for the residue shift using `shiftBitsTrace` on the canonical binary representations of `p` and `r.val`. The input representations and table access are outside this trace; its count is the explicit trace model's operation count, not standard bit-machine complexity.
-- source:
--   Original P10 low-degree sparse-FBDD formalization, building on https://prove2.me/theorems/20163dc8-d2cd-579a-b18b-60bef95cdf78 and https://prove2.me/theorems/88f574f3-76c7-5e41-b67c-09c52c6a92a6 .

import Definitions.hex_68.hex_f6.Def_FbddLow_BinaryOps
import Definitions.hex_ab.hex_52.Def_FbddLow_InstrumentedScan

@[expose] public section

namespace FbddLow.BinaryOps

/-- The bit-stream implementation of the residue shift used in a table cell.
The inputs here are already in canonical binary form; constructing those
representations and table access are not charged by this definition. -/
def memoShiftBitTrace {p : ℕ} (i : ℕ) (r : Fin p) : List Bool × ℕ :=
  shiftBitsTrace p.bits r.val.bits i








end FbddLow.BinaryOps


