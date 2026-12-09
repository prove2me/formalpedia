-- Prove2me | Definitions.hex_8f.hex_6e.Def_Helfgott_MellinRotate
-- name    : Helfgott_MellinRotate
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-09T12:00:44.635704+00:00
-- url     : https://prove2.me/theorems/8f6ebcba-e304-552f-8315-44d1b9bc00f6
-- title:
--   Rotated Gaussian Mellin integrals $J_r$, $D_r$, $P_r$, $G_r$
-- statement:
--   For $s=\sigma+i\tau$ with $\sigma>-2$ and $\delta\in\mathbb R$, the twisted Gaussian Mellin transform $G_\delta(s)=\int_0^\infty t^{s+1}e^{-t^2/2}e(\delta t)dt$. Substituting $t=re^{i\theta}$ ($|\theta|<\pi/4$) gives the rotated integrand $J_r$, its $\theta$-derivative $D_r$, the antiderivative $P_r=rJ_r$, and the rotated integral $G_r(s,\delta,\theta)=\int_0^\infty J_r\,dr$.

import Mathlib
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Gamma

open Complex MeasureTheory Set Filter Topology
open scoped Real

namespace Helfgott

/-- The integrand of `G_δ(s)` after the substitution `t = r e^{iθ}`. -/
noncomputable def Jr (s : ℂ) (δ θ r : ℝ) : ℂ :=
  (r : ℂ) ^ (s + 1) * cexp (θ * I * (s + 2)) *
    cexp (-(r : ℂ) ^ 2 * cexp (2 * θ * I) / 2 + 2 * π * I * δ * r * cexp (θ * I))

/-- The `θ`-derivative of `Jr`. -/
noncomputable def Dr (s : ℂ) (δ θ r : ℝ) : ℂ :=
  Jr s δ θ r * (I * ((s + 2) - (r : ℂ) ^ 2 * cexp (2 * θ * I) + 2 * π * I * δ * r * cexp (θ * I)))

/-- `r · Jr`, whose `r`-derivative is `Dr / i`. -/
noncomputable def Pr (s : ℂ) (δ θ r : ℝ) : ℂ :=
  (r : ℂ) ^ (s + 2) * cexp (θ * I * (s + 2)) *
    cexp (-(r : ℂ) ^ 2 * cexp (2 * θ * I) / 2 + 2 * π * I * δ * r * cexp (θ * I))

/-- The rotated Mellin integral `∫₀^∞ Jr dr`; at `θ = 0` it is `G_δ(s)`. -/
noncomputable def Gr (s : ℂ) (δ θ : ℝ) : ℂ := ∫ r in Ioi (0:ℝ), Jr s δ θ r

end Helfgott


