-- Prove2me | Definitions.hex_81.hex_d7.Def_TG24E3c3
-- name    : TG24E3c3
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-12T02:01:51.755243+00:00
-- url     : https://prove2.me/theorems/81d7a159-95ac-5b36-89d7-48027a332c4d
-- title:
--   Type I port chunk TG24E3c3
-- statement:
--   Ported chunk of the calr3/ternary-goldbach formalization: TG24E3c3
-- source:
--   https://github.com/calr3/ternary-goldbach

import Definitions.hex_c4.hex_ad.Def_TG24E3c1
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


