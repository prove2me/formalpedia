-- Prove2me | Definitions.hex_5c.hex_a8.Def_TG24E3phiC3PubS
-- name    : TG24E3phiC3PubS
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-15T14:37:57.19725+00:00
-- url     : https://prove2.me/theorems/5ca837ed-01d1-5e90-9ac7-c0e556392c3c

import Definitions.hex_61.hex_bf.Def_TG24E3aC3PubS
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


