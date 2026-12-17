-- Prove2me | Definitions.hex_b2.hex_96.Def_Young_Hybrid_SInftyMainShift
-- name    : Young_Hybrid_SInftyMainShift
-- status  : Definition
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:22:00.51291+00:00
-- url     : https://prove2.me/theorems/b296a190-ae19-5840-9b10-0026f820d4c4
-- title:
--   Young hybrid large sieve: SInftyMainShift definitions
-- statement:
--   Definitions for module `SInftyMainShift` of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358.
--
--   This bundle declares:
--
--   - `Young.Hybrid.rMain`: The residue part of the split $r$-sum.
--   - `Young.Hybrid.rShift`: The shifted part of the split $r$-sum.
--   - `Young.Hybrid.mainInfF`: The residue part of the $O₊$ summand.
--   - `Young.Hybrid.shiftInfF`: The shifted part of the $O₊$ summand.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b193a61cf816dd758b6a55b000b3be0569e3005a/Young/Young/Hybrid/SInftyMainShift.lean

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Definitions.hex_20.hex_86.Def_EH_LargeSieve
import Definitions.hex_d3.hex_d8.Def_Young_Hybrid_Bootstrap
import Definitions.hex_fd.hex_50.Def_Young_Hybrid_CharDetect
import Definitions.hex_f6.hex_9b.Def_Young_Hybrid_Characters
import Definitions.hex_39.hex_73.Def_Young_Hybrid_ConductorSplit
import Definitions.hex_24.hex_2e.Def_Young_Hybrid_Delta2
import Definitions.hex_bb.hex_fa.Def_Young_Hybrid_Discrete
import Definitions.hex_36.hex_b3.Def_Young_Hybrid_Duality
import Definitions.hex_bd.hex_fd.Def_Young_Hybrid_DyadicPartition
import Definitions.hex_d9.hex_51.Def_Young_Hybrid_Gaussian
import Definitions.hex_9d.hex_07.Def_Young_Hybrid_GcdParam
import Definitions.hex_2b.hex_d0.Def_Young_Hybrid_HybridSieve
import Definitions.hex_ca.hex_40.Def_Young_Hybrid_Lemma54
import Definitions.hex_ce.hex_b9.Def_Young_Hybrid_MellinShift
import Definitions.hex_12.hex_13.Def_Young_Hybrid_MonoN
import Definitions.hex_a5.hex_02.Def_Young_Hybrid_MonoQ
import Definitions.hex_e3.hex_27.Def_Young_Hybrid_Norm
import Definitions.hex_0f.hex_e8.Def_Young_Hybrid_PrimeBlock
import Definitions.hex_87.hex_f8.Def_Young_Hybrid_Prop53Chars
import Definitions.hex_b0.hex_f8.Def_Young_Hybrid_Prop53Expand
import Definitions.hex_5e.hex_7c.Def_Young_Hybrid_Prop53Regroup
import Definitions.hex_0d.hex_34.Def_Young_Hybrid_Reduction
import Definitions.hex_ff.hex_34.Def_Young_Hybrid_SInfty
import Definitions.hex_32.hex_fa.Def_Young_Hybrid_SInftyDetect
import Definitions.hex_64.hex_d3.Def_Young_Hybrid_SInftyDual
import Definitions.hex_04.hex_fe.Def_Young_Hybrid_SInftyPrim
import Definitions.hex_26.hex_94.Def_Young_Hybrid_Separation
import Definitions.hex_f1.hex_dd.Def_Young_Hybrid_SmoothWeight
import Definitions.hex_cb.hex_ee.Def_Young_Hybrid_Statement
import Definitions.hex_2a.hex_85.Def_Young_Hybrid_Trivial
import Definitions.hex_0f.hex_74.Def_Young_Hybrid_WHatDecay
import Definitions.hex_f6.hex_ea.Def_Young_Hybrid_ZSeries
import Mathlib

/-!
# `O₊` = residue part + shifted part (blueprint, Prop. 5.5, Step 8)

Combining character detection (`sum_offPlus_detect`) with the split and shifted `r`-sum
(`sum_r_split`), the `O₊` summand `sInfF g₁ g₂ x y` becomes `mainInfF + shiftInfF`
(`sInfF_eq_add`), for every `g₁, g₂` with `m₂ ≥ 1`. In particular this holds in each term of the
Möbius expansion, so (`sum_offPlus_main_shift`)

`∑_q w(q/Q) qk O₊(qk) = ∑_{g,e} μμ ∑_{x,y} 1[…] mainInfF + ∑_{g,e} μμ ∑_{x,y} 1[…] shiftInfF`.

The residue part carries `w̃^♯(1) P(1) ν_c(1) δ(1)` and no power of `D`; the shifted part carries
`(2D/(k r₀ c Q))^{ε+iy−1}` on the line `Re s = ε`.
-/

open Finset ArithmeticFunction Complex
open scoped ArithmeticFunction.Moebius ComplexConjugate

namespace Young.Hybrid

open scoped Classical in
/-- The residue part of the split `r`-sum. -/
noncomputable def rMain (w : YWeight) (Q : ℝ) (k g d B J m₁ m₂ : ℕ) : ℂ :=
  ∑ j ∈ range (J + 2), ∑ r₀ ∈ Icc 1 B, ∑ x ∈ allPrim B,
    if (∀ p, p.Prime → p ∣ r₀ → p ∣ k * g) ∧ Nat.Coprime x.1 (k * g * (m₁ * m₂)) ∧
        ((r₀ * x.1 : ℕ) : ℝ) ≤ 4 * 2 ^ j / (k * Q) then
      indC m₁ m₂ (d * k * r₀) * (x.2 m₁ * conj (x.2 m₂)) *
        (omega0 (2 * ((m₁ - m₂ : ℕ) : ℝ) / 2 ^ j) : ℂ) *
        ((x.1.totient : ℂ)⁻¹ * (((Q * k / 2 : ℝ) : ℂ) *
          (mellinW (wDual w) 1 * (eProd 1 * nuFac x.1 1 * deltaFac x.1 (k * g * (m₁ * m₂)) 1))))
    else 0

open scoped Classical in
/-- The shifted part of the split `r`-sum. -/
noncomputable def rShift (w : YWeight) (Q ε : ℝ) (k g d B J m₁ m₂ : ℕ) : ℂ :=
  ∑ j ∈ range (J + 2), ∑ r₀ ∈ Icc 1 B, ∑ x ∈ allPrim B,
    if (∀ p, p.Prime → p ∣ r₀ → p ∣ k * g) ∧ Nat.Coprime x.1 (k * g * (m₁ * m₂)) ∧
        ((r₀ * x.1 : ℕ) : ℝ) ≤ 4 * 2 ^ j / (k * Q) then
      indC m₁ m₂ (d * k * r₀) * (x.2 m₁ * conj (x.2 m₂)) *
        (omega0 (2 * ((m₁ - m₂ : ℕ) : ℝ) / 2 ^ j) : ℂ) *
        ((x.1.totient : ℂ)⁻¹ * (((Q * k / 2 : ℝ) : ℂ) *
          (1 / (2 * Real.pi) * ∫ y : ℝ, mellinW (wDual w) (ε + y * I) *
            ((2 * (((m₁ - m₂ : ℕ) : ℝ) / (k * r₀ * x.1 * Q)) : ℝ) : ℂ) ^ (ε + y * I - 1) *
            zCont x.1 (k * g * (m₁ * m₂)) (ε + y * I))))
    else 0



open scoped Classical in
/-- The residue part of the `O₊` summand. -/
noncomputable def mainInfF (w : YWeight) (Q T : ℝ) (k B J : ℕ) (α : ℕ × ℕ → ℂ) (g₁ g₂ : ℕ)
    (x y : ℕ × ℕ) : ℂ :=
  if mTwo g₁ g₂ x y < mOne g₁ g₂ x y then
    α x * conj (α y) * wHat w T (Real.log (mOne g₁ g₂ x y) - Real.log (mTwo g₁ g₂ x y)) *
      ∑ d ∈ (g₁ * g₂).divisors, (μ d : ℂ) *
        rMain w Q k (g₁ * g₂) d B J (mOne g₁ g₂ x y) (mTwo g₁ g₂ x y)
  else 0

open scoped Classical in
/-- The shifted part of the `O₊` summand. -/
noncomputable def shiftInfF (w : YWeight) (Q T ε : ℝ) (k B J : ℕ) (α : ℕ × ℕ → ℂ) (g₁ g₂ : ℕ)
    (x y : ℕ × ℕ) : ℂ :=
  if mTwo g₁ g₂ x y < mOne g₁ g₂ x y then
    α x * conj (α y) * wHat w T (Real.log (mOne g₁ g₂ x y) - Real.log (mTwo g₁ g₂ x y)) *
      ∑ d ∈ (g₁ * g₂).divisors, (μ d : ℂ) *
        rShift w Q ε k (g₁ * g₂) d B J (mOne g₁ g₂ x y) (mTwo g₁ g₂ x y)
  else 0







end Young.Hybrid


