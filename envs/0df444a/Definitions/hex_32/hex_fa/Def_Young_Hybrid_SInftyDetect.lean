-- Prove2me | Definitions.hex_32.hex_fa.Def_Young_Hybrid_SInftyDetect
-- name    : Young_Hybrid_SInftyDetect
-- status  : Definition
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T15:54:07.849312+00:00
-- url     : https://prove2.me/theorems/32fa0803-0be7-5eab-a856-36d6176a205d
-- title:
--   Young hybrid large sieve: SInftyDetect definitions
-- statement:
--   Definitions for module `SInftyDetect` of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358.
--
--   This bundle declares:
--
--   - `Young.Hybrid.mOne`: $m_1 = (a_1/g_1)(b_2/g_2)$.
--   - `Young.Hybrid.mTwo`: $m_2 = (a_2/g_1)(b_1/g_2)$.
--   - `Young.Hybrid.sInfF`: **The $O₊$ summand as a function of the gcds $g_1, g_2$**, after character detection of $dkr \mid  m_1 - m_2$, with $r \le  B$.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b193a61cf816dd758b6a55b000b3be0569e3005a/Young/Young/Hybrid/SInftyDetect.lean

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Definitions.hex_20.hex_86.Def_EH_LargeSieve
import Definitions.hex_d3.hex_d8.Def_Young_Hybrid_Bootstrap
import Definitions.hex_f6.hex_9b.Def_Young_Hybrid_Characters
import Definitions.hex_39.hex_73.Def_Young_Hybrid_ConductorSplit
import Definitions.hex_24.hex_2e.Def_Young_Hybrid_Delta2
import Definitions.hex_bb.hex_fa.Def_Young_Hybrid_Discrete
import Definitions.hex_36.hex_b3.Def_Young_Hybrid_Duality
import Definitions.hex_d9.hex_51.Def_Young_Hybrid_Gaussian
import Definitions.hex_9d.hex_07.Def_Young_Hybrid_GcdParam
import Definitions.hex_2b.hex_d0.Def_Young_Hybrid_HybridSieve
import Definitions.hex_ca.hex_40.Def_Young_Hybrid_Lemma54
import Definitions.hex_12.hex_13.Def_Young_Hybrid_MonoN
import Definitions.hex_a5.hex_02.Def_Young_Hybrid_MonoQ
import Definitions.hex_e3.hex_27.Def_Young_Hybrid_Norm
import Definitions.hex_0f.hex_e8.Def_Young_Hybrid_PrimeBlock
import Definitions.hex_0d.hex_34.Def_Young_Hybrid_Reduction
import Definitions.hex_ff.hex_34.Def_Young_Hybrid_SInfty
import Definitions.hex_f1.hex_dd.Def_Young_Hybrid_SmoothWeight
import Definitions.hex_cb.hex_ee.Def_Young_Hybrid_Statement
import Definitions.hex_2a.hex_85.Def_Young_Hybrid_Trivial
import Definitions.hex_0f.hex_74.Def_Young_Hybrid_WHatDecay
import Mathlib

/-!
# Character detection in `O₊` (blueprint, Prop. 5.5, Step 6)

After the divisor switch (`sum_offPlus_eq`), the pair `(x, y)` enters through
`m₁ = a₁b₂/g`, `m₂ = a₂b₁/g` and the condition `dkr ∣ D = m₁ − m₂`. Since `(m₁, m₂) = 1`, the
condition is detected exactly by all characters mod `ℓ = dkr`, with no coprimality side terms:
`1[ℓ ∣ m₁ − m₂] = φ(ℓ)⁻¹ ∑_{χ mod ℓ} χ(m₁) \bar χ(m₂)` (`dvd_sub_detect`).

With `g₁ = (a₁, a₂)`, `g₂ = (b₁, b₂)` we have `g = g₁g₂`, `m₁ = (a₁/g₁)(b₂/g₂)` and
`m₂ = (a₂/g₁)(b₁/g₂)` (`crossGcd_eq`, `cross_div_eq`). The summand of `O₊` is then a function
`sInfF g₁ g₂ x y` of the gcds, evaluated at the true gcds (`offPlus_summand_eq`), and the Möbius
step of `SInftyGcd` frees `g₁, g₂` from `x, y` (`sum_offPlus_detect`).
-/

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius ComplexConjugate

namespace Young.Hybrid

/-- `m₁ = (a₁/g₁)(b₂/g₂)`. -/
def mOne (g₁ g₂ : ℕ) (x y : ℕ × ℕ) : ℕ := (x.1 / g₁) * (y.2 / g₂)

/-- `m₂ = (a₂/g₁)(b₁/g₂)`. -/
def mTwo (g₁ g₂ : ℕ) (x y : ℕ × ℕ) : ℕ := (y.1 / g₁) * (x.2 / g₂)













open scoped Classical in
/-- **The `O₊` summand as a function of the gcds `g₁, g₂`**, after character detection of
`dkr ∣ m₁ − m₂`, with `r ≤ B`. -/
noncomputable def sInfF (w : YWeight) (Q T : ℝ) (k B : ℕ) (α : ℕ × ℕ → ℂ) (g₁ g₂ : ℕ)
    (x y : ℕ × ℕ) : ℂ :=
  if mTwo g₁ g₂ x y < mOne g₁ g₂ x y then
    α x * conj (α y) *
      wHat w T (Real.log (mOne g₁ g₂ x y) - Real.log (mTwo g₁ g₂ x y)) *
        ∑ d ∈ (g₁ * g₂).divisors, (μ d : ℂ) * ∑ r ∈ Icc 1 B,
          ((d * k * r).totient : ℂ)⁻¹ *
            (∑ χ : DirichletCharacter ℂ (d * k * r),
              χ (mOne g₁ g₂ x y) * conj (χ (mTwo g₁ g₂ x y))) *
            ((w.w ((((mOne g₁ g₂ x y - mTwo g₁ g₂ x y : ℕ) : ℝ) / (k * r)) / Q) : ℂ) *
              ((((mOne g₁ g₂ x y - mTwo g₁ g₂ x y : ℕ) : ℝ) / (k * r) * k : ℝ) : ℂ))
  else 0





end Young.Hybrid


