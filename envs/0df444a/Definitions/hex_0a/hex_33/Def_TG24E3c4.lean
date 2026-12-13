-- Prove2me | Definitions.hex_0a.hex_33.Def_TG24E3c4
-- name    : TG24E3c4
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-12T02:02:35.063088+00:00
-- url     : https://prove2.me/theorems/0a337b11-62ab-548d-88b4-2d50b0ccbc2b
-- title:
--   Type I port chunk TG24E3c4
-- statement:
--   Ported chunk of the calr3/ternary-goldbach formalization: TG24E3c4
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
theorem c4 : outerCs sV.tv sV.dl.reverse 121 864 = 7467429181422689309115335932181925403651976228372396032346797 := by
  unfold sV
  decide +kernel

end TernaryGoldbach.MinorArcs.G2TailNum


