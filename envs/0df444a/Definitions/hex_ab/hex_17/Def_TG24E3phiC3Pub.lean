-- Prove2me | Definitions.hex_ab.hex_17.Def_TG24E3phiC3Pub
-- name    : TG24E3phiC3Pub
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-14T03:27:51.926888+00:00
-- url     : https://prove2.me/theorems/ab17a3ec-3f34-582d-9497-197ccb292e4f
-- title:
--   TG24E3phiC3 (public mirror)
-- statement:
--   Public mirror of TG24E3phiC3.
-- source:
--   https://github.com/calr3/ternary-goldbach

import Definitions.hex_79.hex_8b.Def_TG24E3aC3Pub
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


