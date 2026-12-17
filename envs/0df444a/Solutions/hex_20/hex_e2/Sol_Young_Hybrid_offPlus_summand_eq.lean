-- Prove2me | solution 1 for Young.Hybrid.offPlus_summand_eq
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T17:08:28.782232+00:00
-- url     : https://prove2.me/submissions/b26be657-5da8-4988-b8dd-0b860ffa6c04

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
import Theorems.hex_2a.hex_8e.Thm_Young_Hybrid_coprime_mOne_mTwo
import Theorems.hex_9d.hex_2a.Thm_Young_Hybrid_crossGcd_eq
import Theorems.hex_e7.hex_2a.Thm_Young_Hybrid_crossGcd_pos
import Theorems.hex_d3.hex_f9.Thm_Young_Hybrid_cross_div_eq
import Theorems.hex_5b.hex_c7.Thm_Young_Hybrid_cross_eq_mul
import Theorems.hex_14.hex_b8.Thm_Young_Hybrid_dvd_sub_detect
import Theorems.hex_49.hex_d4.Thm_Young_Hybrid_mem_pairs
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

open scoped Classical in
/-- **The `O₊` summand at the true gcds**, for any `B ≥ ⌊N⌋²`. -/
theorem solution (w : YWeight) {Q T N : ℝ} {k B : ℕ} (hk : k ≠ 0) (α : ℕ × ℕ → ℂ)
    (hNB : ⌊N⌋₊ * ⌊N⌋₊ ≤ B) {x y : ℕ × ℕ} (hx : x ∈ pairs N) (hy : y ∈ pairs N) :
    (if y.1 * x.2 < x.1 * y.2 then
        α x * conj (α y) * wHat w T (logRatio x y) *
          ∑ d ∈ (crossGcd x y).divisors, (μ d : ℂ) *
            ∑ r ∈ (crossDiff x y).divisors with d * k * r ∣ crossDiff x y,
              (w.w (((crossDiff x y / (k * r) : ℕ) : ℝ) / Q) : ℂ) *
                ((crossDiff x y / (k * r) * k : ℕ) : ℂ)
      else 0) =
      sInfF w Q T k B α (Nat.gcd x.1 y.1) (Nat.gcd x.2 y.2) x y := by
  obtain ⟨hx1, hx2, -⟩ := mem_pairs hx
  obtain ⟨hy1, hy2, -⟩ := mem_pairs hy
  unfold sInfF
  rw [← crossGcd_eq hx hy]
  have hg := crossGcd_pos hx hy
  obtain ⟨e1, e2⟩ := cross_eq_mul hx hy
  set g := crossGcd x y
  set m₁ := mOne (Nat.gcd x.1 y.1) (Nat.gcd x.2 y.2) x y
  set m₂ := mTwo (Nat.gcd x.1 y.1) (Nat.gcd x.2 y.2) x y
  have hD : crossDiff x y = m₁ - m₂ := by
    unfold crossDiff
    obtain ⟨h1, h2⟩ := cross_div_eq hx hy
    rw [h1, h2]
  have hlt : y.1 * x.2 < x.1 * y.2 ↔ m₂ < m₁ := by
    rw [e1, e2]; exact Nat.mul_lt_mul_left hg
  by_cases h : m₂ < m₁
  swap
  · rw [if_neg (fun h' ↦ h (hlt.1 h')), if_neg h]
  rw [if_pos (hlt.2 h), if_pos h]
  have hm₂ : 0 < m₂ := by
    have : 0 < y.1 * x.2 := Nat.mul_pos hy1 hx2
    rw [e2] at this; exact Nat.pos_of_mul_pos_left this
  have hlog : logRatio x y = Real.log m₁ - Real.log m₂ := by
    unfold logRatio
    rw [e1, e2]; push_cast
    rw [Real.log_mul (by exact_mod_cast hg.ne') (by exact_mod_cast (hm₂.trans h).ne'),
      Real.log_mul (by exact_mod_cast hg.ne') (by exact_mod_cast hm₂.ne')]
    ring
  rw [hlog, hD]
  congr 1
  refine sum_congr rfl fun d hd ↦ ?_
  congr 1
  have hd0 : d ≠ 0 := Nat.pos_iff_ne_zero.1 (Nat.pos_of_mem_divisors hd)
  have hD0 : m₁ - m₂ ≠ 0 := by omega
  have hB : m₁ - m₂ ≤ B := by
    refine le_trans ?_ hNB
    have hm1 : m₁ ≤ x.1 * y.2 := by rw [e1]; exact Nat.le_mul_of_pos_left _ hg
    have hb1 : x.1 ≤ ⌊N⌋₊ := (mem_Icc.1 (mem_product.1 (mem_filter.1 hx).1).1).2
    have hb2 : y.2 ≤ ⌊N⌋₊ := (mem_Icc.1 (mem_product.1 (mem_filter.1 hy).1).2).2
    exact (Nat.sub_le _ _).trans (hm1.trans (Nat.mul_le_mul hb1 hb2))
  rw [sum_filter]
  rw [← sum_subset (s₁ := (m₁ - m₂).divisors) (s₂ := Icc 1 B)]
  · refine sum_congr rfl fun r hr ↦ ?_
    have hr0 : r ≠ 0 := Nat.pos_iff_ne_zero.1 (Nat.pos_of_mem_divisors hr)
    have hℓ : d * k * r ≠ 0 := mul_ne_zero (mul_ne_zero hd0 hk) hr0
    rw [← mul_assoc, ← dvd_sub_detect
      (coprime_mOne_mTwo hx hy) h hℓ]
    split_ifs with hdiv
    · have hkr : k * r ∣ m₁ - m₂ := (Dvd.intro_left d (by ring)).trans hdiv
      have hc : (((m₁ - m₂) / (k * r) : ℕ) : ℝ) = ((m₁ - m₂ : ℕ) : ℝ) / (k * r) := by
        rw [Nat.cast_div hkr (by positivity)]; push_cast; ring
      have hcC : (((m₁ - m₂) / (k * r) : ℕ) : ℂ) = ((m₁ - m₂ : ℕ) : ℂ) / (k * r) := by
        rw [Nat.cast_div hkr (by positivity)]; push_cast; ring
      push_cast
      rw [hc, hcC]
      push_cast
      field_simp
    · ring
  · intro r hr
    exact mem_Icc.2 ⟨Nat.pos_of_mem_divisors hr,
      (Nat.divisor_le hr).trans hB⟩
  · intro r _ hr
    have : ¬ d * k * r ∣ m₁ - m₂ := fun hdiv ↦
      hr (Nat.mem_divisors.2 ⟨(Dvd.intro_left (d * k) rfl).trans hdiv, hD0⟩)
    have hℓ : d * k * r ≠ 0 := by
      have := (mem_Icc.1 ‹r ∈ Icc 1 _›).1
      exact mul_ne_zero (mul_ne_zero hd0 hk) (by omega)
    rw [← mul_assoc, ← dvd_sub_detect
      (coprime_mOne_mTwo hx hy) h hℓ, if_neg this]
    ring
