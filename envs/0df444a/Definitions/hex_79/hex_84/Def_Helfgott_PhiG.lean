-- Prove2me | Definitions.hex_79.hex_84.Def_Helfgott_PhiG
-- name    : Helfgott_PhiG
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-09T10:26:37.116073+00:00
-- url     : https://prove2.me/theorems/7984101c-be3b-5bd4-bd1c-6b073c85eb98
-- statement:
--   Define Phi(u)=exp(-u/2)*phi(exp(-u)) for phi a complex-valued function on the reals.

import Mathlib

open Complex MeasureTheory Set Filter
open scoped Real

namespace Helfgott

/-- `Φ(u) = e^{−u/2} φ(e^{−u})`: the vertical Mellin transform of `φ` at `1/2` is `𝓕 Φ`. -/
noncomputable def PhiG (φ : ℝ → ℂ) (u : ℝ) : ℂ :=
  Real.exp (-(1 / 2) * u) • φ (Real.exp (-u))

end Helfgott


