-- Prove2me | Definitions.hex_91.hex_c3.Def_TG24E3c5C3Pub
-- name    : TG24E3c5C3Pub
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-14T03:36:56.826117+00:00
-- url     : https://prove2.me/theorems/91c3de1a-69a8-570c-97a6-2f46162eb449
-- title:
--   TG24E3c5C3 (public mirror)
-- statement:
--   Public mirror of axiom-free definition pack TG24E3c5C3 for verify import.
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
theorem c5 : outerCs sV.tv sV.dl.reverse 985 4015 = 5012887994109491603631877293724988299705891573971618310891104 := by
  unfold sV
  decide +kernel

end TernaryGoldbach.MinorArcs.G2TailNum


