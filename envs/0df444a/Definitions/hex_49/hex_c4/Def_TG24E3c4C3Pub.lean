-- Prove2me | Definitions.hex_49.hex_c4.Def_TG24E3c4C3Pub
-- name    : TG24E3c4C3Pub
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-14T03:30:50.759649+00:00
-- url     : https://prove2.me/theorems/49c47405-6615-52eb-b459-14acb1799ce9
-- title:
--   TG24E3c4C3 (public mirror)
-- statement:
--   Public mirror of axiom-free definition pack TG24E3c4C3 for verify import.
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
theorem c4 : outerCs sV.tv sV.dl.reverse 121 864 = 7467429181422689309115335932181925403651976228372396032346797 := by
  unfold sV
  decide +kernel

end TernaryGoldbach.MinorArcs.G2TailNum


