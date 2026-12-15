-- Prove2me | Definitions.hex_80.hex_bc.Def_TG24E3c3C3PubS
-- name    : TG24E3c3C3PubS
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-15T14:34:03.369641+00:00
-- url     : https://prove2.me/theorems/80bc4279-6324-5739-99fd-60d1897063c3

import Definitions.hex_20.hex_f2.Def_TG24E3c1C3PubS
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


