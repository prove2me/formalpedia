-- Prove2me | Definitions.hex_49.hex_a9.Def_Helfgott_SsumAPI
-- name    : Helfgott_SsumAPI
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-09T16:21:22.642769+00:00
-- url     : https://prove2.me/theorems/49a990da-4302-5fa5-8a14-d1ad7f1d083f
-- title:
--   The exponential-sum side of the explicit formula for ζ

import Mathlib
import Definitions.hex_ec.hex_c5.Def_Helfgott_ZetaAPI
import Definitions.hex_5a.hex_59.Def_Helfgott_ZeroRect

open Complex MeasureTheory Set Filter Topology Metric
open scoped Real Topology ArithmeticFunction.vonMangoldt

namespace Helfgott

/-- `S_χ(δ,x) = Σ_n Λ(n) χ(n) e(δn/x) η(n/x)`, `η(t) = t² e^{−t²/2}`. -/
noncomputable def SsumG {N : ℕ} (χ : DirichletCharacter ℂ N) (φ : ℝ → ℂ) (x : ℝ) : ℂ :=
  ∑' n : ℕ, (Λ n : ℂ) * χ n * φ (n / x)

/-- `S_χ(δ, x)` with the smoothing `fδ`. -/
noncomputable def Ssum {N : ℕ} (χ : DirichletCharacter ℂ N) (δ x : ℝ) : ℂ :=
  ∑' n : ℕ, (Λ n : ℂ) * χ n * fδ δ (n / x)

end Helfgott


