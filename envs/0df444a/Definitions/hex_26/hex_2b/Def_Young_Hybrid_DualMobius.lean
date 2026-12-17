-- Prove2me | Definitions.hex_26.hex_2b.Def_Young_Hybrid_DualMobius
-- name    : Young_Hybrid_DualMobius
-- status  : Definition
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:38:44.750576+00:00
-- url     : https://prove2.me/theorems/262bf1ad-7262-5766-aec4-8f7487de320e
-- title:
--   Young hybrid large sieve: DualMobius definitions
-- statement:
--   Definitions for module `DualMobius` of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358.
--
--   This bundle declares:
--
--   - `Young.Hybrid.primeProd`: $g_t = \prod _{p \in  t} p$.
--   - `Young.Hybrid.dualFac0`: The numerator-free dual factor $D_0(s) = N^s q^{1-2s} \gamma _{1-s}(u) L(2-2s, \chi _0) / (E(1-s-iu) E'(1-s+iu))$.
--   - `Young.Hybrid.mobCoef`: The coefficient of the $(t_1, t_2)$ piece.
--   - `Young.Hybrid.dualFacH`: $D_H(s) = N^s H(s) q^{1-2s} \gamma _{1-s}(u) L(2 - 2s, \chi _0)$.
--   - `Young.Hybrid.H0`: The reciprocal Euler factors $H_0(s) = (E(1-s-iu) E'(1-s+iu))^{-1}$.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b193a61cf816dd758b6a55b000b3be0569e3005a/Young/Young/Hybrid/DualMobius.lean

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Definitions.hex_47.hex_ec.Def_Young_Hybrid_DualExpand
import Definitions.hex_9f.hex_8c.Def_Young_Hybrid_DualShift
import Definitions.hex_d8.hex_6e.Def_Young_Hybrid_DualSum
import Definitions.hex_64.hex_88.Def_Young_Hybrid_ElemMellin
import Definitions.hex_31.hex_e1.Def_Young_Hybrid_FEPair
import Definitions.hex_94.hex_be.Def_Young_Hybrid_GammaDeriv
import Definitions.hex_eb.hex_58.Def_Young_Hybrid_GammaFactor
import Definitions.hex_62.hex_ba.Def_Young_Hybrid_GammaRatio
import Definitions.hex_9d.hex_4e.Def_Young_Hybrid_GaussWeight
import Definitions.hex_d9.hex_51.Def_Young_Hybrid_Gaussian
import Definitions.hex_e5.hex_2e.Def_Young_Hybrid_LFunGrowth
import Definitions.hex_f6.hex_ea.Def_Young_Hybrid_ZSeries
import Mathlib

set_option maxHeartbeats 1600000

/-!
# Möbius expansion of the Euler factors in the dual (Theorem 1.5, stage E)

`E(w) = ∏_{p | M} (1 - χ*(p) p^{-w}) = Σ_{t ⊆ {p | M}} (∏_{p ∈ t} -χ*(p)) g_t^{-w}`, `g_t = ∏_{p ∈ t} p`.
Expanding the numerator `E(s - iu) E'(s + iu)` of `R(s, u)` writes the dual factor `D` as a finite
combination of the numerator-free factors `D₀` at the shifted lengths `N / (g₁ g₂)`
(`dualFac_expand`). This is Young's `g`-variable, which lets each piece be truncated at its own
dual length.
-/

open Complex MeasureTheory Finset

namespace Young.Hybrid

/-- `g_t = ∏_{p ∈ t} p`. -/
def primeProd (t : Finset ℕ) : ℕ := ∏ p ∈ t, p







/-- The numerator-free dual factor `D₀(s) = N^s q^{1-2s} γ_{1-s}(u) L(2-2s, χ₀) / (E(1-s-iu) E'(1-s+iu))`. -/
noncomputable def dualFac0 (q M : ℕ) [NeZero M] (χs : DirichletCharacter ℂ q) (u N : ℝ) (s : ℂ) : ℂ :=
  (N : ℂ) ^ s * ((q : ℂ) ^ (1 - 2 * s) * gammaFac (1 - s) u) *
    DirichletCharacter.LFunctionTrivChar M (2 * (1 - s)) /
      (eulerFac M χs (1 - s - (u : ℂ) * I) * eulerFac M χs⁻¹ (1 - s + (u : ℂ) * I))

/-- The coefficient of the `(t₁, t₂)` piece. -/
noncomputable def mobCoef {q : ℕ} (χs : DirichletCharacter ℂ q) (u : ℝ) (t₁ t₂ : Finset ℕ) : ℂ :=
  (∏ p ∈ t₁, -χs p) * (∏ p ∈ t₂, -χs⁻¹ p) * ((primeProd t₁ : ℕ) : ℂ) ^ ((u : ℂ) * I) *
    ((primeProd t₂ : ℕ) : ℂ) ^ (-((u : ℂ) * I))





/-- `D_H(s) = N^s H(s) q^{1-2s} γ_{1-s}(u) L(2 - 2s, χ₀)`. -/
noncomputable def dualFacH (q M : ℕ) [NeZero M] (H : ℂ → ℂ) (u N : ℝ) (s : ℂ) : ℂ :=
  (N : ℂ) ^ s * H s * ((q : ℂ) ^ (1 - 2 * s) * gammaFac (1 - s) u) *
    DirichletCharacter.LFunctionTrivChar M (2 * (1 - s))



/-- The reciprocal Euler factors `H₀(s) = (E(1-s-iu) E'(1-s+iu))⁻¹`. -/
noncomputable def H0 {q : ℕ} (M : ℕ) (χs : DirichletCharacter ℂ q) (u : ℝ) (s : ℂ) : ℂ :=
  (eulerFac M χs (1 - s - (u : ℂ) * I) * eulerFac M χs⁻¹ (1 - s + (u : ℂ) * I))⁻¹









end Young.Hybrid


