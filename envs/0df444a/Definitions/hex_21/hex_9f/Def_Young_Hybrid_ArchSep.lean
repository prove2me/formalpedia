-- Prove2me | Definitions.hex_21.hex_9f.Def_Young_Hybrid_ArchSep
-- name    : Young_Hybrid_ArchSep
-- status  : Definition
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T15:56:42.350119+00:00
-- url     : https://prove2.me/theorems/219f26b2-2839-54bd-bad5-cb8e52960268
-- title:
--   Young hybrid large sieve: ArchSep definitions
-- statement:
--   Definitions for module `ArchSep` of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358.
--
--   This bundle declares:
--
--   - `Young.Hybrid.gfLoc`: $f(r) = \gamma _s(r) \varphi (r/T')$.
--   - `Young.Hybrid.gfLoc1`: $f'$.
--   - `Young.Hybrid.gfLoc2`: $f″$.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b193a61cf816dd758b6a55b000b3be0569e3005a/Young/Young/Hybrid/ArchSep.lean

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Definitions.hex_94.hex_be.Def_Young_Hybrid_GammaDeriv
import Definitions.hex_eb.hex_58.Def_Young_Hybrid_GammaFactor
import Definitions.hex_62.hex_ba.Def_Young_Hybrid_GammaRatio
import Definitions.hex_26.hex_94.Def_Young_Hybrid_Separation
import Mathlib

/-!
# Archimedean separation of variables (Theorem 1.5, stage A2: Young's Lemma 4.3)

For a smooth bump `φ` supported in `[-2, 2]`, `T′ ≥ 1` with `T′ ≤ 2(1 + T′|x|)` on the support
(so `|r| ≍ T′` there, or `T′ = 1`), and `s = σ + iy` with `0 < σ₀ ≤ σ ≤ 1/2`, the function
`f(r) = γ_s(r) φ(r/T′)` is the inverse Fourier transform of `η = 𝓕 f`, and
`∫ |η| ≤ C M_φ (1 + |y|)^5 (T′)^{2σ - 1}` (`archSep`). Here `M_φ` bounds `φ, φ′, φ″`.

Proof: `|η(u)| ≤ ∫|f|` and `(2πu)²|η(u)| ≤ ∫|f″|`, so `(1 + (T′u)²)|η(u)| ≤ ∫|f| + T′²∫|f″|`;
integrate `(1 + (T′u)²)⁻¹`. The derivative bounds come from `gammaFac_deriv_bounds`.
-/

open MeasureTheory Set Complex FourierTransform Filter Topology
open scoped ContDiff

namespace Young.Hybrid

/-! ### Smoothness of `r ↦ γ_s(r)` -/





/-! ### `L¹` bound for the Fourier transform from two derivatives -/





/-! ### The localized gamma factor -/

/-- `f(r) = γ_s(r) φ(r/T′)`. -/
noncomputable def gfLoc (s : ℂ) (φ : ℝ → ℝ) (T' r : ℝ) : ℂ := gammaFac s r * (φ (r / T') : ℂ)

/-- `f′`. -/
noncomputable def gfLoc1 (s : ℂ) (φ : ℝ → ℝ) (T' r : ℝ) : ℂ :=
  gammaFac s r * gfL s r * (φ (r / T') : ℂ) + gammaFac s r * ((deriv φ (r / T') / T' : ℝ) : ℂ)

/-- `f″`. -/
noncomputable def gfLoc2 (s : ℂ) (φ : ℝ → ℝ) (T' r : ℝ) : ℂ :=
  gammaFac s r * (gfL s r ^ 2 + gfL' s r) * (φ (r / T') : ℂ) +
    2 * (gammaFac s r * gfL s r) * ((deriv φ (r / T') / T' : ℝ) : ℂ) +
    gammaFac s r * ((deriv (deriv φ) (r / T') / T' ^ 2 : ℝ) : ℂ)











/-! ### Pointwise bounds -/







/-! ### Lemma 4.3′ -/



end Young.Hybrid


