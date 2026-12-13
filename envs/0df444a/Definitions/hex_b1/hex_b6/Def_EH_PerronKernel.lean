-- Prove2me | Definitions.hex_b1.hex_b6.Def_EH_PerronKernel
-- name    : EH_PerronKernel
-- status  : Definition
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T12:13:36.267983+00:00
-- url     : https://prove2.me/theorems/b1b6a074-fd32-5d7d-aed8-b0f630d14b19
-- title:
--   The smoothed Perron weight and kernel
-- statement:
--   For $c > 0$ defines $f_c(v) = e^{-cv} - e^{-(c+1)v}$ for $v \ge 0$ and $f_c(v) = 0$ for $v < 0$ (`perronFun`), and the kernel
--   $$K_c(\xi) = \frac{1}{(c + 2\pi i\xi)(c + 1 + 2\pi i\xi)}$$
--   (`perronKernel`), the Fourier transform of $f_c$.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/2653db2e9421baf04ce87840cfd879d31b2b5924/ElliottHalberstam/ElliottHalberstam/PerronKernel.lean

import Mathlib

open MeasureTheory Complex Real Set Filter FourierTransform

namespace ElliottHalberstam

/-- The kernel `1/((c + 2πiξ)(c + 1 + 2πiξ))`. -/
noncomputable def perronKernel (c ξ : ℝ) : ℂ :=
  1 / (((c : ℂ) + 2 * π * ξ * I) * ((c : ℂ) + 1 + 2 * π * ξ * I))

/-- The function `v ↦ e^{-cv} − e^{-(c+1)v}` on `v ≥ 0`, extended by zero. -/
noncomputable def perronFun (c v : ℝ) : ℂ :=
  if 0 ≤ v then cexp (-(c : ℂ) * v) - cexp (-((c : ℂ) + 1) * v) else 0

end ElliottHalberstam


