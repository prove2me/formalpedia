-- Prove2me | solution 1 for Young.Hybrid.dvd_sub_detect
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:46:57.089486+00:00
-- url     : https://prove2.me/submissions/18845192-0031-48b9-80b6-cc3f9ae8ef33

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
import Theorems.hex_5f.hex_60.Thm_Young_Hybrid_sum_char_mul_conj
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

/-- **Exact character detection**: for coprime `m₂ < m₁` and `ℓ ≠ 0`,
`1[ℓ ∣ m₁ − m₂] = φ(ℓ)⁻¹ ∑_{χ mod ℓ} χ(m₁) \bar χ(m₂)`. -/
theorem solution {m₁ m₂ ℓ : ℕ} (hc : Nat.Coprime m₁ m₂) (hlt : m₂ < m₁) (hℓ : ℓ ≠ 0) :
    (if ℓ ∣ m₁ - m₂ then (1 : ℂ) else 0) =
      (ℓ.totient : ℂ)⁻¹ * ∑ χ : DirichletCharacter ℂ ℓ, χ m₁ * conj (χ m₂) := by
  have : NeZero ℓ := ⟨hℓ⟩
  have hφ : (ℓ.totient : ℂ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.2 (Nat.pos_of_ne_zero hℓ)).ne'
  rw [sum_char_mul_conj]
  have hiff : ℓ ∣ m₁ - m₂ ↔ Nat.Coprime m₂ ℓ ∧ (m₁ : ZMod ℓ) = m₂ := by
    constructor
    · intro h
      refine ⟨?_, ?_⟩
      · set e := Nat.gcd m₂ ℓ
        have h1 : e ∣ m₁ - m₂ := (Nat.gcd_dvd_right _ _).trans h
        have h2 : e ∣ m₂ := Nat.gcd_dvd_left _ _
        have h3 : e ∣ m₁ := by
          have := Nat.dvd_add h1 h2
          rwa [Nat.sub_add_cancel hlt.le] at this
        have : e ∣ Nat.gcd m₁ m₂ := Nat.dvd_gcd h3 h2
        rw [hc] at this
        exact Nat.dvd_one.1 this
      · exact ((ZMod.natCast_eq_natCast_iff _ _ _).2 ((Nat.modEq_iff_dvd' hlt.le).2 h)).symm
    · rintro ⟨-, h⟩
      exact (Nat.modEq_iff_dvd' hlt.le).1 ((ZMod.natCast_eq_natCast_iff _ _ _).1 h.symm)
  by_cases h : ℓ ∣ m₁ - m₂
  · rw [if_pos h, if_pos (hiff.1 h), inv_mul_cancel₀ hφ]
  · rw [if_neg h, if_neg (fun h' ↦ h (hiff.2 h')), mul_zero]
