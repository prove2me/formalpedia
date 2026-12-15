-- Prove2me | Definitions.hex_aa.hex_70.Def_TG24E3c4C3PubS
-- name    : TG24E3c4C3PubS
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-15T14:35:44.448217+00:00
-- url     : https://prove2.me/theorems/aa704a34-9a9f-5e95-b9cc-1a7d3752a495

import Definitions.hex_20.hex_f2.Def_TG24E3c1C3PubS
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


