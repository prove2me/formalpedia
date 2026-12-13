-- Prove2me | Definitions.hex_ad.hex_d8.Def_LL_KLEndpoint92_smoothingG
-- name    : LL_KLEndpoint92_smoothingG
-- status  : Definition
-- author  : @sthubbar
-- created : 2026-12-13T19:37:22.401679+00:00
-- url     : https://prove2.me/theorems/add87a78-3c2e-5b70-9aec-ff44766b7c0d
-- title:
--   Smoothing kernel $G(s)$
-- statement:
--   For natural $m$, reals $\delta,u$ and complex $s$, $G(s)=\frac{e^{su}-1}{s}\cdot\frac{1}{e^u-1}$ times the weight transform at $s$; Lean division by $s=0$ gives $0$.

import Mathlib
import Definitions.hex_f1.hex_eb.Def_LL_KLEndpoint92_weightTransform

namespace LL_KLEndpoint92

noncomputable section

open Real Set MeasureTheory

noncomputable def smoothingG (m : ℕ) (δ u : ℝ) (s : ℂ) : ℂ :=
  ((Complex.exp (s * u) - 1) / s) / ((Real.exp u - 1 : ℝ) : ℂ) * weightTransform m δ s

end

end LL_KLEndpoint92


