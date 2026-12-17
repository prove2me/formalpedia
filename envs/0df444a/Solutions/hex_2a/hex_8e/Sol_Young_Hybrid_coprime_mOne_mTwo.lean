-- Prove2me | solution 1 for Young.Hybrid.coprime_mOne_mTwo
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T17:00:46.820036+00:00
-- url     : https://prove2.me/submissions/fcd29211-58c1-47b8-b53e-c3e11c31d7a0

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
import Definitions.hex_32.hex_fa.Def_Young_Hybrid_SInftyDetect
import Definitions.hex_f1.hex_dd.Def_Young_Hybrid_SmoothWeight
import Definitions.hex_cb.hex_ee.Def_Young_Hybrid_Statement
import Definitions.hex_2a.hex_85.Def_Young_Hybrid_Trivial
import Definitions.hex_0f.hex_74.Def_Young_Hybrid_WHatDecay
import Theorems.hex_e7.hex_2a.Thm_Young_Hybrid_crossGcd_pos
import Theorems.hex_d3.hex_f9.Thm_Young_Hybrid_cross_div_eq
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























end Young.Hybrid



open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius ComplexConjugate
open Young
open Young.Hybrid

theorem solution {N : ℝ} {x y : ℕ × ℕ} (hx : x ∈ pairs N) (hy : y ∈ pairs N) :
    Nat.Coprime (mOne (Nat.gcd x.1 y.1) (Nat.gcd x.2 y.2) x y)
      (mTwo (Nat.gcd x.1 y.1) (Nat.gcd x.2 y.2) x y) := by
  obtain ⟨h1, h2⟩ := cross_div_eq hx hy
  rw [← h1, ← h2]
  exact Nat.coprime_div_gcd_div_gcd (crossGcd_pos hx hy)
