-- Prove2me | Definitions.hex_cb.hex_b7.Def_LL_AvgWaveCoeff1128_s5AvgWave
-- name    : LL_AvgWaveCoeff1128_s5AvgWave
-- status  : Definition
-- author  : @sthubbar
-- created : 2026-11-28T12:37:56.165424+00:00
-- url     : https://prove2.me/theorems/cbb7b60d-4ca2-5ce7-9c2c-b32bf41f2d46
-- title:
--   The square wave averaged over a window, $A_\Delta(y)$
-- statement:
--   s5AvgWave Δ y is $\frac1{2\Delta}\int_{y-\Delta}^{y+\Delta}(-1)^{\lfloor t\rfloor}\,dt$, the average of the square wave $(-1)^{\lfloor t\rfloor}$ over $[y-\Delta,y+\Delta]$, as a complex number.

import Mathlib

namespace LL_AvgWaveCoeff1128

noncomputable section

open Filter Topology

noncomputable def s5AvgWave (Δ y : ℝ) : ℂ :=
  ((1 / (2 * Δ) : ℝ) : ℂ) * ∫ t in (y - Δ)..(y + Δ), (-1 : ℂ) ^ ⌊t⌋

end

end LL_AvgWaveCoeff1128


