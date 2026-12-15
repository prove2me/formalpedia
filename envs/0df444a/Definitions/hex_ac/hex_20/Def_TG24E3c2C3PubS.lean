-- Prove2me | Definitions.hex_ac.hex_20.Def_TG24E3c2C3PubS
-- name    : TG24E3c2C3PubS
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-15T14:29:07.023755+00:00
-- url     : https://prove2.me/theorems/ac20c444-1fb0-5c77-ac62-a6dc6a85ca13

import Definitions.hex_20.hex_f2.Def_TG24E3c1C3PubS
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


