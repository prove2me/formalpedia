-- Prove2me | Definitions.hex_87.hex_ae.Def_HelfA1Coef3
-- name    : HelfA1Coef3
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-14T14:07:36.788466+00:00
-- url     : https://prove2.me/theorems/87ae70b5-d2fb-5ae1-a800-1b46c8a9cf3b
-- title:
--   a1 coefficients on A2 bridge
-- statement:
--   a1 coefficients on the A2 clean bridge.
-- source:
--   calr3/ternary-goldbach

import Mathlib
import Definitions.hex_53.hex_3a.Def_A2CleanBridgeV2
set_option maxHeartbeats 4000000
namespace TernaryGoldbach.MinorArcs

noncomputable def a1G (L : ℝ) : ℝ := Real.log (L - 6.0119) - 0.732

noncomputable def a1F0 (L : ℝ) : ℝ := 1.7882 * Real.log (L - 1.7917) + 0.9549

noncomputable def a1F2 (L : ℝ) : ℝ := 1.7882 * Real.log (2 * L) + 0.9549

/-- The secondary terms of case (a1), divided by `T^{5/2}`. -/

noncomputable def a1X0 (L : ℝ) : ℝ := (L - 8.09) + (L - 1.0986) * a1G L

noncomputable def a1B0 (L : ℝ) : ℝ := 0.15107 * (L - 8.09) + 0.0501

noncomputable def a1SEC (L : ℝ) : ℝ :=
  4 * (0.49075 * (√6 / 4 * (√1.03 * 2.0795 * √(L + 0.9809)) +
    0.007143 * (√(2 * L - 7.1106) * (L - 6.0119)) +
    1.73207 * (√(L - 1.0986) + 1 / √(L - 1.0986)) + 0.028572 * √(2 * L - 7.1106))) +
  8 * 1.4262 * 1.73207 * √(0.24083 * 0.50001) +
  4 * √(0.24083 * a1F2 L / 2) * (0.057144 + 0.13418 * √(2 * L))
end TernaryGoldbach.MinorArcs


