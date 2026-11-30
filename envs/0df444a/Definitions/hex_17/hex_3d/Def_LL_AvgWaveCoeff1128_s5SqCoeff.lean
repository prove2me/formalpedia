-- Prove2me | Definitions.hex_17.hex_3d.Def_LL_AvgWaveCoeff1128_s5SqCoeff
-- name    : LL_AvgWaveCoeff1128_s5SqCoeff
-- status  : Definition
-- author  : @sthubbar
-- created : 2026-11-28T12:33:15.891114+00:00
-- url     : https://prove2.me/theorems/173df666-1a9b-5a48-a427-24507a3576c5
-- title:
--   The coefficients $c_\Delta(h)$
-- statement:
--   s5SqCoeff Δ h is $\frac{2}{\pi h}\cdot\frac{\sin(\pi h\Delta)}{\pi h\Delta}\cdot(-i)$ when the integer $h$ is odd, and $0$ when $h$ is even.

import Mathlib

namespace LL_AvgWaveCoeff1128

noncomputable section

open Filter Topology

noncomputable def s5SqCoeff (Δ : ℝ) (h : ℤ) : ℂ :=
  if Odd h then
    ((2 / (Real.pi * h) * (Real.sin (Real.pi * h * Δ) / (Real.pi * h * Δ)) : ℝ) : ℂ) *
      (-Complex.I)
  else 0

end

end LL_AvgWaveCoeff1128


