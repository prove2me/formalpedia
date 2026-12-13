-- Prove2me | Definitions.hex_a1.hex_55.Def_TG24E3c5
-- name    : TG24E3c5
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-12T02:04:36.714314+00:00
-- url     : https://prove2.me/theorems/a155788b-7195-507c-af60-3e4222c9ba04
-- title:
--   Type I port chunk TG24E3c5
-- statement:
--   Ported chunk of the calr3/ternary-goldbach formalization: TG24E3c5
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
theorem c5 : outerCs sV.tv sV.dl.reverse 985 4015 = 5012887994109491603631877293724988299705891573971618310891104 := by
  unfold sV
  decide +kernel

end TernaryGoldbach.MinorArcs.G2TailNum


