-- Prove2me | Definitions.hex_20.hex_e3.Def_TG24E3c5C3PubS
-- name    : TG24E3c5C3PubS
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-15T14:36:29.545854+00:00
-- url     : https://prove2.me/theorems/20e3edcd-a68f-523a-9766-6e7252a782a6

import Definitions.hex_20.hex_f2.Def_TG24E3c1C3PubS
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


