-- Prove2me | Definitions.hex_95.hex_b5.Def_Helfgott_LineAPI
-- name    : Helfgott_LineAPI
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-09T15:31:39.495077+00:00
-- url     : https://prove2.me/theorems/95b5cd13-3b51-58c8-8a89-ffe51d75f143
-- title:
--   Half-line Mellin datum for ζ: Fhalf, FhalfD, fline, flineD

import Mathlib
import Definitions.hex_ec.hex_c5.Def_Helfgott_ZetaAPI
import Definitions.hex_8f.hex_6e.Def_Helfgott_MellinRotate

open Complex MeasureTheory Set Filter Topology Metric
open scoped Real Topology

namespace Helfgott

/-- `F_δ(u) = e^{−u/2} fδ(e^{−u})`, the `u`-variable whose Fourier transform is `G_δ(1/2+it)`. -/
noncomputable def Fhalf (δ u : ℝ) : ℂ := Real.exp (-(1 / 2) * u) • fδ δ (Real.exp (-u))

/-- The integrand of the derivative `f'(t)`. -/
noncomputable def FhalfD (δ x : ℝ) : ℂ := (-2 * π * I * x) • Fhalf δ x

/-- `f(t) = G_δ(1/2 + it)`. -/
noncomputable def fline (δ t : ℝ) : ℂ := Gr (((1 / 2 : ℝ) : ℂ) + t * I) δ 0

/-- `f'(t) = (1/2π) · 𝓕 FhalfD (t/2π)`. -/
noncomputable def flineD (δ t : ℝ) : ℂ := (1 / (2 * π) : ℝ) • FourierTransform.fourier (FhalfD δ) (t / (2 * π))

end Helfgott


