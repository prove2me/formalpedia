-- Prove2me | solution 1 for FriedCrossing.TwinRate.wMinus_at_cddp
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T04:54:57.120256+00:00
-- url     : https://prove2.me/submissions/c013edbe-bbaf-4e7b-8421-156777709b6c

import Definitions.hex_01.hex_bb.Def_B1s_fried_crossing_9_03
import Definitions.hex_c5.hex_dd.Def_B1s_fried_crossing_rate_9_07

set_option autoImplicit true
set_option linter.style.header false
open FriedCrossing
open Filter Topology
open FriedCrossing.TwinRate
namespace FriedCrossing.TwinRate
theorem _root_.solution {r₀ : ℝ} (hr₀ : 0 < r₀) : wMinus r₀ 0 = 0 := by
  unfold wMinus disc
  rw [mul_zero, sub_zero, Real.sqrt_sq hr₀.le]; ring
end FriedCrossing.TwinRate
