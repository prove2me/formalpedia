-- Prove2me | Definitions.hex_53.hex_15.Def_TG24E3c2
-- name    : TG24E3c2
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-12T01:59:59.231579+00:00
-- url     : https://prove2.me/theorems/5315fcc3-ced4-5509-a62b-8d6f14ec6a8b
-- title:
--   Type I port chunk TG24E3c2
-- statement:
--   Ported chunk of the calr3/ternary-goldbach formalization: TG24E3c2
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
theorem c2 : outerCs sV.tv sV.dl.reverse 2 14 = 6628953818152484606266947207405655882581876380767571970608722 := by
  unfold sV
  decide +kernel

end TernaryGoldbach.MinorArcs.G2TailNum


