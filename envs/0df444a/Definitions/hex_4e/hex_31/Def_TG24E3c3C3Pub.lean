-- Prove2me | Definitions.hex_4e.hex_31.Def_TG24E3c3C3Pub
-- name    : TG24E3c3C3Pub
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-14T03:35:10.079453+00:00
-- url     : https://prove2.me/theorems/4e315e3f-2184-5281-827f-0d0daafe40f2
-- title:
--   TG24E3c3C3 (public mirror)
-- statement:
--   Public mirror of TG24E3c3C3.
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
theorem c3 : outerCs sV.tv sV.dl.reverse 16 105 = 7395033447170010406381527693579814496274912422418275316218396 := by
  unfold sV
  decide +kernel

end TernaryGoldbach.MinorArcs.G2TailNum


