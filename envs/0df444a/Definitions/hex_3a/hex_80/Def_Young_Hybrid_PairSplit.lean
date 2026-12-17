-- Prove2me | Definitions.hex_3a.hex_80.Def_Young_Hybrid_PairSplit
-- name    : Young_Hybrid_PairSplit
-- status  : Definition
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:43:13.598886+00:00
-- url     : https://prove2.me/theorems/3a80d500-19b2-5150-ac08-dc24b491ef19
-- title:
--   Young hybrid large sieve: PairSplit definitions
-- statement:
--   Definitions for module `PairSplit` of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358.
--
--   This bundle declares:
--
--   - `Young.Hybrid.xc`: $x_c = ab$ for $c = (a - 1, b - 1)$.
--   - `Young.Hybrid.dualW`: The dual weight on $Re s = \sigma $: $W_\sigma (x) = (1/2\pi ) \int  w̃(s) D_0(s) x^{s-1} dt$.
--   - `Young.Hybrid.polar0`: The polar term $w̃(1/2) (N/x)^{1/2} H_0(1/2) \prod _{p | M} (1 - 1/p) / 2$.
--   - `Young.Hybrid.gN`: $N_g = N / (g_1 g_2)$.
--   - `Young.Hybrid.copLe`: The coprime pairs with $ab \le  Y$.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b193a61cf816dd758b6a55b000b3be0569e3005a/Young/Young/Hybrid/PairSplit.lean

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Definitions.hex_47.hex_ec.Def_Young_Hybrid_DualExpand
import Definitions.hex_26.hex_2b.Def_Young_Hybrid_DualMobius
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

/-!
# The split of an off-diagonal pair kernel (Theorem 1.5, stage E)

Combining the dual expansion, the Möbius expansion of the Euler factors and the shift past
`s = 1/2`, an off-diagonal pair kernel is the elementary polar term plus three error pieces
(`pairKernel_split`).
-/

open Complex MeasureTheory Finset

namespace Young.Hybrid







/-! ### The dual weights -/

/-- `x_c = ab` for `c = (a - 1, b - 1)`. -/
def xc (c : CopPair) : ℕ := (c.1.1 + 1) * (c.1.2 + 1)



/-- The dual weight on `Re s = σ`: `W_σ(x) = (1/2π) ∫ w̃(s) D₀(s) x^{s-1} dt`. -/
noncomputable def dualW (q M : ℕ) [NeZero M] (χs : DirichletCharacter ℂ q) (u N σ : ℝ) (x : ℕ) : ℂ :=
  1 / (2 * Real.pi) * ∫ t : ℝ, gwM ((σ : ℂ) + t * I) *
    (dualFac0 q M χs u N ((σ : ℂ) + t * I) * (x : ℂ) ^ (-(1 - ((σ : ℂ) + t * I))))

/-- The polar term `w̃(1/2) (N/x)^{1/2} H₀(1/2) ∏_{p | M} (1 - 1/p) / 2`. -/
noncomputable def polar0 {q : ℕ} (M : ℕ) (χs : DirichletCharacter ℂ q) (u N : ℝ) (x : ℕ) : ℂ :=
  gwM ((1 / 2 : ℝ) : ℂ) * (((N / x : ℝ)) : ℂ) ^ (((1 / 2 : ℝ) : ℂ)) *
    H0 M χs u (1 / 2) * (∏ p ∈ M.primeFactors, (1 - (p : ℂ)⁻¹)) / 2





/-! ### Splitting a `tsum` along a finite set -/



/-- `N_g = N / (g₁ g₂)`. -/
noncomputable def gN (N : ℝ) (t₁ t₂ : Finset ℕ) : ℝ := N / (primeProd t₁ * primeProd t₂ : ℕ)







/-! ### Truncation -/

/-- The coprime pairs with `ab ≤ Y`. -/
noncomputable def copLe (Y : ℝ) : Finset CopPair :=
  ((range (⌊Y⌋₊ + 1) ×ˢ range (⌊Y⌋₊ + 1)).subtype
    (fun i : ℕ × ℕ ↦ Nat.Coprime (i.1 + 1) (i.2 + 1))).filter fun c ↦ (xc c : ℝ) ≤ Y











end Young.Hybrid


