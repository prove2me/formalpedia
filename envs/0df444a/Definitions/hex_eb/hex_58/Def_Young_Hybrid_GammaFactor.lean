-- Prove2me | Definitions.hex_eb.hex_58.Def_Young_Hybrid_GammaFactor
-- name    : Young_Hybrid_GammaFactor
-- status  : Definition
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T15:53:19.155296+00:00
-- url     : https://prove2.me/theorems/eb58ea0a-3257-5e87-a653-1c4a85c3edef
-- title:
--   Young hybrid large sieve: GammaFactor definitions
-- statement:
--   Definitions for module `GammaFactor` of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358.
--
--   This bundle declares:
--
--   - `Young.Hybrid.digammaErr`: $\psi (z) - log z + 1/(2z)$.
--   - `Young.Hybrid.gammaFac`: Young's gamma factor (4.4): $\gamma _s(r) = Γ_\mathbb R(s+ir)Γ_\mathbb R(s-ir) / (Γ_\mathbb R(1-s+ir)Γ_\mathbb R(1-s-ir))$.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b193a61cf816dd758b6a55b000b3be0569e3005a/Young/Young/Hybrid/GammaFactor.lean

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Definitions.hex_62.hex_ba.Def_Young_Hybrid_GammaRatio
import Mathlib

/-!
# The gamma factor `γ_s(r)` of Young's (4.4) (Theorem 1.5, stage A1)

* `norm_deriv_digamma_sub_inv_le`: `|ψ'(z) - 1/z| ≤ C_δ/|z|²` for `Re z ≥ δ`, by the Cauchy
  estimate applied to `ψ(z) - log z + 1/(2z)`.
-/

open Filter Topology MeasureTheory Set Metric

namespace Young.Hybrid

/-- `ψ(z) - log z + 1/(2z)`. -/
noncomputable def digammaErr (z : ℂ) : ℂ := Complex.digamma z - Complex.log z + 1 / (2 * z)












/-! ### The gamma factor and its size -/

/-- Young's gamma factor (4.4): `γ_s(r) = Γ_ℝ(s+ir)Γ_ℝ(s-ir) / (Γ_ℝ(1-s+ir)Γ_ℝ(1-s-ir))`. -/
noncomputable def gammaFac (s : ℂ) (r : ℝ) : ℂ :=
  Complex.Gammaℝ (s + r * Complex.I) * Complex.Gammaℝ (s - r * Complex.I) /
    (Complex.Gammaℝ (1 - s + r * Complex.I) * Complex.Gammaℝ (1 - s - r * Complex.I))













end Young.Hybrid


