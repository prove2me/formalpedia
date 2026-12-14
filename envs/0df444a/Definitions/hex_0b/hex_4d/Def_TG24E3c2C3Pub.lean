-- Prove2me | Definitions.hex_0b.hex_4d.Def_TG24E3c2C3Pub
-- name    : TG24E3c2C3Pub
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-14T03:31:29.371776+00:00
-- url     : https://prove2.me/theorems/0b4d2542-9d33-50b0-816a-b291262d3c78
-- title:
--   TG24E3c2C3 (public mirror)
-- statement:
--   Public mirror of axiom-free definition pack TG24E3c2C3 for verify import.
-- source:
--   https://github.com/calr3/ternary-goldbach

import Definitions.hex_fc.hex_65.Def_TG24E3c1C3Pub
open MeasureTheory
open scoped BigOperators Classical
open Finset
open ArithmeticFunction (moebius sigma)
open scoped ArithmeticFunction.Moebius ArithmeticFunction.sigma

namespace TernaryGoldbach.MinorArcs.G2TailNum

open TernaryGoldbach.MinorArcs.T2K

set_option maxHeartbeats 0 in
theorem c2 : outerCs sV.tv sV.dl.reverse 2 14 = 6628953818152484606266947207405655882581876380767571970608722 := by
  unfold sV
  decide +kernel

end TernaryGoldbach.MinorArcs.G2TailNum


