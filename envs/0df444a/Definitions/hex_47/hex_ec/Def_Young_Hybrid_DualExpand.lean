-- Prove2me | Definitions.hex_47.hex_ec.Def_Young_Hybrid_DualExpand
-- name    : Young_Hybrid_DualExpand
-- status  : Definition
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:21:54.818214+00:00
-- url     : https://prove2.me/theorems/47eceec3-c35e-521a-a104-7f46a165d15a
-- title:
--   Young hybrid large sieve: DualExpand definitions
-- statement:
--   Definitions for module `DualExpand` of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358.
--
--   This bundle declares:
--
--   - `Young.Hybrid.Rfac`: The ratio of Euler factors $R(s, u)$.
--   - `Young.Hybrid.zeta2`: $Σ_{n \ge  1} n^{-2}$.
--   - `Young.Hybrid.dualFac`: $D(s) = N^s R(s,u) q^{1-2s} \gamma _{1-s}(u) L(2 - 2s, \chi _0)$.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b193a61cf816dd758b6a55b000b3be0569e3005a/Young/Young/Hybrid/DualExpand.lean

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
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

/-!
# The dual expansion of the pair kernel (Theorem 1.5, stage E)

For `χ` induced by a primitive even `χ* ≠ 1` mod `q`, shifting the pair kernel to `Re s = -ε`,
applying the functional equation and factoring the gcd gives
`K_χ(u) = Σ_{(a,b)=1} χ(a) \bar χ(b) (a/b)^{iu} (1/2π) ∫ w̃(s) D(s) (ab)^{s-1} dt`, `s = -ε + it`,
where `D(s) = N^s R(s,u) q^{1-2s} γ_{1-s}(u) L(2 - 2s, χ₀)` (`dual_expand`).
-/

open Complex MeasureTheory Finset

namespace Young.Hybrid

/-! ### The Euler factor ratio -/







/-- The ratio of Euler factors `R(s, u)`. -/
noncomputable def Rfac {q : ℕ} (M : ℕ) (χs : DirichletCharacter ℂ q) (s : ℂ) (u : ℝ) : ℂ :=
  eulerFac M χs (s - (u : ℂ) * I) * eulerFac M χs⁻¹ (s + (u : ℂ) * I) /
    (eulerFac M χs (1 - s - (u : ℂ) * I) * eulerFac M χs⁻¹ (1 - s + (u : ℂ) * I))



/-! ### `L(2 - 2s, χ₀)` and `γ_{1-s}` -/

/-- `Σ_{n ≥ 1} n^{-2}`. -/
noncomputable def zeta2 : ℝ := ∑' n : ℕ, ((((n + 1 : ℕ) : ℝ)) ^ 2)⁻¹













/-! ### The dual factor -/

/-- `D(s) = N^s R(s,u) q^{1-2s} γ_{1-s}(u) L(2 - 2s, χ₀)`. -/
noncomputable def dualFac (q M : ℕ) [NeZero M] (χs : DirichletCharacter ℂ q) (u N : ℝ) (s : ℂ) : ℂ :=
  (N : ℂ) ^ s * Rfac M χs s u * ((q : ℂ) ^ (1 - 2 * s) * gammaFac (1 - s) u) *
    DirichletCharacter.LFunctionTrivChar M (2 * (1 - s))





/-! ### The dual expansion -/







end Young.Hybrid


