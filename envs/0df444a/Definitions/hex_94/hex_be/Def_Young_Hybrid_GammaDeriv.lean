-- Prove2me | Definitions.hex_94.hex_be.Def_Young_Hybrid_GammaDeriv
-- name    : Young_Hybrid_GammaDeriv
-- status  : Definition
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T15:54:20.990484+00:00
-- url     : https://prove2.me/theorems/94be1b69-bd21-561e-8265-e848a87f9e8b
-- title:
--   Young hybrid large sieve: GammaDeriv definitions
-- statement:
--   Definitions for module `GammaDeriv` of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358.
--
--   This bundle declares:
--
--   - `Young.Hybrid.digC`: The constant in $|\psi '(z) - 1/z| \le  C/|z|^2$.
--   - `Young.Hybrid.digK`: The constant in $|\psi '(z)| \le  K/|z|$.
--   - `Young.Hybrid.segRad`: The radius $m = (\sigma _0/4)(1 + |r|)/(1 + |y|)$.
--   - `Young.Hybrid.gammaFacC`: The gamma factor as a function of complex $w$.
--   - `Young.Hybrid.gfL`: $L = \gamma '/\gamma $.
--   - `Young.Hybrid.gfL'`: $L'$.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b193a61cf816dd758b6a55b000b3be0569e3005a/Young/Young/Hybrid/GammaDeriv.lean

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Definitions.hex_eb.hex_58.Def_Young_Hybrid_GammaFactor
import Definitions.hex_62.hex_ba.Def_Young_Hybrid_GammaRatio
import Mathlib

/-!
# Derivatives of the gamma factor `γ_s(r)` (Theorem 1.5, stage A1)

For `0 < σ₀ ≤ σ ≤ 1/2` and all real `y`, `r` (with `s = σ + iy`):
`|∂_r^j γ_s(r)| ≤ C (1 + |y|)^5 (1 + |r|)^{2σ - 1 - j}` for `j ≤ 2`.

The proof writes `γ' = γ L` with `L = (i/2)(ψ(a₊) - ψ(b₊) - ψ(a₋) + ψ(b₋))`, where
`a₊ = (s + ir)/2`, `b₊ = (1 - s + ir)/2`, `a₋ = (s - ir)/2`, `b₋ = (1 - s - ir)/2`.
Each pair `a, b` differs by `s - 1/2`, and the segment between them stays at distance
`≥ (σ₀/4)(1 + |r|)/(1 + |y|)` from `0`; so the mean value theorem with `|ψ'(z)| ≪ 1/|z|`
bounds `L`, and `ψ'(z) = 1/z + O(|z|^{-2})` bounds `L'`.
-/

open Filter Topology Set Metric

namespace Young.Hybrid

/-- The constant in `|ψ'(z) - 1/z| ≤ C/|z|²`. -/
noncomputable def digC (δ : ℝ) : ℝ := 1 / 2 + 2 * (8 / δ + 4) / (3 * δ)

/-- The constant in `|ψ'(z)| ≤ K/|z|`. -/
noncomputable def digK (δ : ℝ) : ℝ := 1 + digC δ / δ











/-! ### Distance from `0` along the segments -/

/-- The radius `m = (σ₀/4)(1 + |r|)/(1 + |y|)`. -/
noncomputable def segRad (σ₀ y r : ℝ) : ℝ := σ₀ * (1 + |r|) / (4 * (1 + |y|))









/-! ### Derivatives -/



/-- The gamma factor as a function of complex `w`. -/
noncomputable def gammaFacC (s w : ℂ) : ℂ :=
  Complex.Gammaℝ (s + w * Complex.I) * Complex.Gammaℝ (s - w * Complex.I) /
    (Complex.Gammaℝ (1 - s + w * Complex.I) * Complex.Gammaℝ (1 - s - w * Complex.I))



/-- `L = γ'/γ`. -/
noncomputable def gfL (s w : ℂ) : ℂ :=
  Complex.I / 2 * (Complex.digamma ((s + w * Complex.I) / 2) -
    Complex.digamma ((1 - s + w * Complex.I) / 2) -
    (Complex.digamma ((s - w * Complex.I) / 2) - Complex.digamma ((1 - s - w * Complex.I) / 2)))

/-- `L'`. -/
noncomputable def gfL' (s w : ℂ) : ℂ :=
  -(1 / 4) * ((deriv Complex.digamma ((s + w * Complex.I) / 2) -
    deriv Complex.digamma ((1 - s + w * Complex.I) / 2)) +
    (deriv Complex.digamma ((s - w * Complex.I) / 2) -
      deriv Complex.digamma ((1 - s - w * Complex.I) / 2)))













/-! ### Bounds for `L` and `L'` -/









/-! ### The derivative bounds -/





end Young.Hybrid


