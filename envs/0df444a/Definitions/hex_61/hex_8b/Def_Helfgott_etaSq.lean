-- Prove2me | Definitions.hex_61.hex_8b.Def_Helfgott_etaSq
-- name    : Helfgott_etaSq
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-09T10:38:51.176288+00:00
-- url     : https://prove2.me/theorems/618b9ce3-789f-56bc-a6c0-ab8642df8018
-- title:
--   Squared Gaussian profile $\eta(v)^2$
-- statement:
--   Define $\eta(v)^2=(v^2e^{-v^2/2})^2$, the square of the profile $\eta(v)=v^2e^{-v^2/2}$ whose $L^2$ norm and logarithmic moment furnish the two Plancherel constants $0.6647$ and $0.1707$.

import Mathlib

open Complex MeasureTheory Set Filter
open scoped Real

namespace Helfgott

/-- `η(v)² = (v² e^{−v²/2})²`, the squared modulus of the standard Gaussian bump profile. -/
noncomputable def etaSq (v : ℝ) : ℝ := (v ^ 2 * Real.exp (-v ^ 2 / 2)) ^ 2

end Helfgott


