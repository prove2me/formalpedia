-- Prove2me | Definitions.hex_ec.hex_c5.Def_Helfgott_ZetaAPI
-- name    : Helfgott_ZetaAPI
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-09T11:42:51.374008+00:00
-- url     : https://prove2.me/theorems/ecc56284-d7aa-550d-85e6-ac91bbe10278
-- title:
--   The $\zeta$-side interface: $f_\delta$, $\zeta_F$, $B_\zeta$, $B'_\zeta$, $\theta_\delta$, $E_A$, $E_B$, $\rho_A$, $\rho_B$, $h_\zeta$
-- statement:
--   The smoothing $f_\delta(t)=t^2e^{-t^2/2}e(\delta t)$, the entire function $\zeta_F=(s-1)\zeta(s)$ with $\zeta_F(1)=1$, the growth data $B_\zeta$ and $B'_\zeta$, the shift $\theta_\delta=0.28/(1+|\delta|)$, the regime constants $E_B(T_0)=0.892T_0e^{-0.1598T_0}$, $E_A(T_0,\delta)=0.588u_0^2e^{-0.1065u_0^2}$, geometric rates $\rho_B,\rho_A(\delta)$, and the integrand $h_\zeta=\zeta'/\zeta\cdot M\cdot x^s$.

import Mathlib

open Complex MeasureTheory Set Filter Metric
open scoped Real

namespace Helfgott

/-- `t² e^{−t²/2} e(δt)` — the smoothing used for `ζ`. -/
noncomputable def fδ (δ t : ℝ) : ℂ :=
  ((t ^ 2 * Real.exp (-t ^ 2 / 2) : ℝ) : ℂ) * cexp (2 * π * I * δ * t)

/-- `(s − 1)ζ(s)`, corrected at `s = 1` to have value `1`. -/
noncomputable def zetaF : ℂ → ℂ := Function.update (fun s ↦ (s - 1) * riemannZeta s) 1 1

/-- `B_ζ(T) = 4·10⁵ (|T|+22)³ e^{π(|T|+10)/2}`. -/
noncomputable def Bz (T : ℝ) : ℝ := 4e5 * (|T| + 22) ^ 3 * Real.exp (π * (|T| + 10) / 2)

/-- `B'_ζ(T) = 5.61·10⁵ (|T|+22)³ (1.25(|T|+11))⁹`. -/
noncomputable def BPz (T : ℝ) : ℝ := 5.61e5 * (|T| + 22) ^ 3 * (1.25 * (|T| + 11)) ^ (9 : ℝ)

/-- `θ_δ = 0.28/(1 + |δ|)`. -/
noncomputable def thetaD (δ : ℝ) : ℝ := 0.28 / (1 + |δ|)

/-- `0.892 T₀ e^{−0.1598 T₀}` (regime B at `T₀`). -/
noncomputable def EB (T0 : ℝ) : ℝ := 0.892 * T0 * Real.exp (-0.1598 * T0)

/-- `0.588 u₀² e^{−0.1065 u₀²}`, `u₀ = T₀/(π|δ|)` (regime A at `T₀`), `0` at `δ = 0`. -/
noncomputable def EA (T0 δ : ℝ) : ℝ :=
  if δ = 0 then 0 else 0.588 * (T0 / (π * |δ|)) ^ 2 * Real.exp (-0.1065 * (T0 / (π * |δ|)) ^ 2)

/-- The geometric decay rate of regime B. -/
noncomputable def rhoB : ℝ := Real.exp (-(0.1398 * 4.4))

/-- The geometric decay rate of regime A. -/
noncomputable def rhoA (δ : ℝ) : ℝ := Real.exp (-(1.93 * 4.4 / (π * (|δ| + 1))))

/-- `ζ'/ζ(s)·M(s)·x^s`. -/
noncomputable def hZeta (φ : ℝ → ℂ) (x : ℝ) (s : ℂ) : ℂ :=
  logDeriv riemannZeta s * (mellin φ s * (x : ℂ) ^ s)

end Helfgott


