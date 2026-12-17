-- Prove2me | solution 1 for Young.Hybrid.hasDerivAt_GammaR_lin
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:52:02.585291+00:00
-- url     : https://prove2.me/submissions/9ff4c363-880c-41db-99c7-9b05545fcfdf

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Definitions.hex_94.hex_be.Def_Young_Hybrid_GammaDeriv
import Definitions.hex_eb.hex_58.Def_Young_Hybrid_GammaFactor
import Definitions.hex_62.hex_ba.Def_Young_Hybrid_GammaRatio
import Theorems.hex_ad.hex_aa.Thm_Young_Hybrid_hasDerivAt_GammaR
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















/-! ### Distance from `0` along the segments -/











/-! ### Derivatives -/























/-! ### Bounds for `L` and `L'` -/









/-! ### The derivative bounds -/





end Young.Hybrid



open Filter Topology Set Metric
open Young
open Young.Hybrid

theorem solution {c k w : ℂ} (h : 0 < (c + w * k).re) :
    HasDerivAt (fun w ↦ Complex.Gammaℝ (c + w * k)) (Complex.Gammaℝ (c + w * k) *
      (Complex.digamma ((c + w * k) / 2) / 2 - Complex.log Real.pi / 2) * k) w := by
  have := (hasDerivAt_GammaR h).comp w (((hasDerivAt_id w).mul_const k).const_add c)
  convert this using 1 <;> first | rfl | (funext w; simp) | simp
