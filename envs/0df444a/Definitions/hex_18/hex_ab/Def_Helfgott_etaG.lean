-- Prove2me | Definitions.hex_18.hex_ab.Def_Helfgott_etaG
-- name    : Helfgott_etaG
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-09T11:24:03.275015+00:00
-- url     : https://prove2.me/theorems/18ab6e64-272e-5fd3-ada1-5e4f3a9766a0
-- title:
--   Gaussian bump profile $\eta(v)=v^2e^{-v^2/2}$
-- statement:
--   Define $\eta(v)=v^2e^{-v^2/2}$ as a complex-valued function of $v\in\mathbb R$; its $L^2$ mass on $(0,\infty)$ is $3\sqrt\pi/8$ and its logarithmic moment is $\le\frac32-\frac{3\sqrt\pi}{4}$.

import Mathlib

open Complex

namespace Helfgott

/-- The Gaussian bump profile $\eta(v) = v^2 e^{-v^2/2}$, seen as a complex-valued function. -/
noncomputable def etaG (v : ℝ) : ℂ := ((v ^ 2 * Real.exp (-v ^ 2 / 2) : ℝ) : ℂ)

end Helfgott


