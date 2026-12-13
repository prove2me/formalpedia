-- Prove2me | Definitions.hex_1d.hex_f2.Def_TG24E3phi
-- name    : TG24E3phi
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-12T01:56:03.358145+00:00
-- url     : https://prove2.me/theorems/1df236ce-ee88-5a86-a8ac-65eb3498c549
-- title:
--   Type I port chunk TG24E3phi
-- statement:
--   Ported chunk of the calr3/ternary-goldbach formalization: TG24E3phi
-- source:
--   https://github.com/calr3/ternary-goldbach

import Definitions.hex_7b.hex_28.Def_TG24E3a
open MeasureTheory
open scoped BigOperators Classical
open Finset
open ArithmeticFunction (moebius sigma)
open scoped ArithmeticFunction.Moebius ArithmeticFunction.sigma

namespace TernaryGoldbach.MinorArcs.G2TailNum

open TernaryGoldbach.MinorArcs.T2K

set_option maxHeartbeats 0 in
theorem phi_ok : sV.Phi = cP := by
  unfold sV
  decide +kernel

end TernaryGoldbach.MinorArcs.G2TailNum


