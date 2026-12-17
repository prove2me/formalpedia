-- Prove2me | Definitions.hex_85.hex_5f.Def_Young_Hybrid_SInftyLine
-- name    : Young_Hybrid_SInftyLine
-- status  : Definition
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:37:00.14852+00:00
-- url     : https://prove2.me/theorems/855f1920-f301-5fb3-8e41-67678c2f41db
-- title:
--   Young hybrid large sieve: SInftyLine definitions
-- statement:
--   Definitions for module `SInftyLine` of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358.
--
--   This bundle declares:
--
--   - `Young.Hybrid.lineInf`: The bounded factor $X^{s-1} \nu _c(s) \delta _d^{(c)}(s)$ on the line $s = \varepsilon  + iy$.
--   - `Young.Hybrid.hrShift`: The $y$-integrand of the shifted $r$-sum, without $\Phi $.
--   - `Young.Hybrid.hInfF`: The $y$-integrand of the shifted part of the $O₊$ summand, without $\Phi $.
--   - `Young.Hybrid.hTot`: The $y$-integrand $H_\infty (y)$ of the whole shifted part of $O₊$, without $\Phi $.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b193a61cf816dd758b6a55b000b3be0569e3005a/Young/Young/Hybrid/SInftyLine.lean

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Definitions.hex_20.hex_86.Def_EH_LargeSieve
import Definitions.hex_d3.hex_d8.Def_Young_Hybrid_Bootstrap
import Definitions.hex_fd.hex_50.Def_Young_Hybrid_CharDetect
import Definitions.hex_f6.hex_9b.Def_Young_Hybrid_Characters
import Definitions.hex_39.hex_73.Def_Young_Hybrid_ConductorSplit
import Definitions.hex_24.hex_2e.Def_Young_Hybrid_Delta2
import Definitions.hex_35.hex_1b.Def_Young_Hybrid_DeltaSep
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
import Definitions.hex_fc.hex_57.Def_Young_Hybrid_Prop53Bound
import Definitions.hex_87.hex_f8.Def_Young_Hybrid_Prop53Chars
import Definitions.hex_b0.hex_f8.Def_Young_Hybrid_Prop53Expand
import Definitions.hex_5e.hex_7c.Def_Young_Hybrid_Prop53Regroup
import Definitions.hex_15.hex_24.Def_Young_Hybrid_Prop53Sep
import Definitions.hex_7e.hex_d8.Def_Young_Hybrid_Prop53Shift
import Definitions.hex_0d.hex_34.Def_Young_Hybrid_Reduction
import Definitions.hex_ff.hex_34.Def_Young_Hybrid_SInfty
import Definitions.hex_32.hex_fa.Def_Young_Hybrid_SInftyDetect
import Definitions.hex_64.hex_d3.Def_Young_Hybrid_SInftyDual
import Definitions.hex_b2.hex_96.Def_Young_Hybrid_SInftyMainShift
import Definitions.hex_04.hex_fe.Def_Young_Hybrid_SInftyPrim
import Definitions.hex_26.hex_94.Def_Young_Hybrid_Separation
import Definitions.hex_f1.hex_dd.Def_Young_Hybrid_SmoothWeight
import Definitions.hex_cb.hex_ee.Def_Young_Hybrid_Statement
import Definitions.hex_2a.hex_85.Def_Young_Hybrid_Trivial
import Definitions.hex_0f.hex_74.Def_Young_Hybrid_WHatDecay
import Definitions.hex_f6.hex_ea.Def_Young_Hybrid_ZSeries
import Mathlib

/-!
# The shifted part of `O₊` as one line integral (blueprint, Prop. 5.5, Step 8)

On `s = ε + iy` the shifted integrand of one `(r₀, χ*)` term is `Φ(y) L(y)` with
`Φ(y) = w̃^♯(s) ζ(s) P(s)` (`phiLine (wDual w)`) and the bounded factor
`L(y) = X^{s−1} ν_c(s) δ_{KM}(s)` (`lineInf`). Pulling the finite sums inside, the whole shifted part
of `O₊` is `(1/2π) ∫ Φ(y) H_∞(y) dy` (`shiftTotal_eq`), where `H_∞(y)` is a finite sum. Its bound,
uniform in `y` up to a power of `1 + |y|`, is the content of the remaining steps.
-/

open Finset ArithmeticFunction Complex MeasureTheory
open scoped ArithmeticFunction.Moebius ComplexConjugate

namespace Young.Hybrid

/-- The bounded factor `X^{s−1} ν_c(s) δ_d^{(c)}(s)` on the line `s = ε + iy`. -/
noncomputable def lineInf (X ε : ℝ) (c d : ℕ) (y : ℝ) : ℂ :=
  (X : ℂ) ^ ((ε : ℂ) + y * I - 1) * nuFac c (ε + y * I) * deltaFac c d (ε + y * I)







/-! ### Finite sums through the integral -/













/-! ### The `r`-sum, the `O₊` summand and the total -/

open scoped Classical in
/-- The `y`-integrand of the shifted `r`-sum, without `Φ`. -/
noncomputable def hrShift (Q ε : ℝ) (k g d B J m₁ m₂ : ℕ) (y : ℝ) : ℂ :=
  ∑ j ∈ range (J + 2), ∑ r₀ ∈ Icc 1 B, ∑ x ∈ allPrim B,
    if (∀ p, p.Prime → p ∣ r₀ → p ∣ k * g) ∧ Nat.Coprime x.1 (k * g * (m₁ * m₂)) ∧
        ((r₀ * x.1 : ℕ) : ℝ) ≤ 4 * 2 ^ j / (k * Q) then
      indC m₁ m₂ (d * k * r₀) * (x.2 m₁ * conj (x.2 m₂)) *
        (omega0 (2 * ((m₁ - m₂ : ℕ) : ℝ) / 2 ^ j) : ℂ) *
        ((x.1.totient : ℂ)⁻¹ * ((Q * k / 2 : ℝ) : ℂ)) *
        lineInf (2 * (((m₁ - m₂ : ℕ) : ℝ) / (k * r₀ * x.1 * Q))) ε x.1 (k * g * (m₁ * m₂)) y
    else 0





open scoped Classical in
/-- The `y`-integrand of the shifted part of the `O₊` summand, without `Φ`. -/
noncomputable def hInfF (w : YWeight) (Q T ε : ℝ) (k B J : ℕ) (α : ℕ × ℕ → ℂ) (g₁ g₂ : ℕ)
    (x y : ℕ × ℕ) (t : ℝ) : ℂ :=
  if mTwo g₁ g₂ x y < mOne g₁ g₂ x y then
    α x * conj (α y) * wHat w T (Real.log (mOne g₁ g₂ x y) - Real.log (mTwo g₁ g₂ x y)) *
      ∑ d ∈ (g₁ * g₂).divisors, (μ d : ℂ) *
        hrShift Q ε k (g₁ * g₂) d B J (mOne g₁ g₂ x y) (mTwo g₁ g₂ x y) t
  else 0





open scoped Classical in
/-- The `y`-integrand `H_∞(y)` of the whole shifted part of `O₊`, without `Φ`. -/
noncomputable def hTot (w : YWeight) (Q T N ε : ℝ) (k B J : ℕ) (α : ℕ × ℕ → ℂ) (t : ℝ) : ℂ :=
  ∑ g₁ ∈ Icc 1 ⌊N⌋₊, ∑ g₂ ∈ Icc 1 ⌊N⌋₊, ∑ e₁ ∈ Icc 1 ⌊N⌋₊, ∑ e₂ ∈ Icc 1 ⌊N⌋₊,
    (μ e₁ : ℂ) * (μ e₂ : ℂ) * ∑ x ∈ pairs N, ∑ y ∈ pairs N,
      if g₁ * e₁ ∣ x.1 ∧ g₁ * e₁ ∣ y.1 ∧ g₂ * e₂ ∣ x.2 ∧ g₂ * e₂ ∣ y.2 then
        hInfF w Q T ε k B J α g₁ g₂ x y t else 0





end Young.Hybrid


