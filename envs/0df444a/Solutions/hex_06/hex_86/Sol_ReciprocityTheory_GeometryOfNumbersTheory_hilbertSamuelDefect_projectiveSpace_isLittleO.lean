-- Prove2me | solution 1 for ReciprocityTheory.GeometryOfNumbersTheory.hilbertSamuelDefect_projectiveSpace_isLittleO
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-02T09:40:15.233144+00:00
-- url     : https://prove2.me/submissions/eb756169-5431-4899-b58e-0d6d75312f26

import Definitions.hex_46.hex_37.Def_ReciprocityTheory_GeometryOfNumbers_AsymptoticSequences_DefectSt
import Mathlib
import Definitions.hex_50.hex_54.Def_ReciprocityTheory_GeometryOfNumbers_AsymptoticSequences_ClosingHS
import Theorems.hex_e9.hex_a0.Thm_ReciprocityTheory_GeometryOfNumbersTheory_hsDefect_two_mul
import Theorems.hex_36.hex_16.Thm_ReciprocityTheory_GeometryOfNumbersTheory_hilbertSamuelDefect_projectiveSpace_abs_le
import Theorems.hex_43.hex_1b.Thm_ReciprocityTheory_GeometryOfNumbersTheory_hilbertSamuelDefect_projectiveSpace_succ_sub_isLittleO

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
namespace ReciprocityTheory.GeometryOfNumbersTheory
open Filter Topology Asymptotics
private theorem eventually_abs_le_half_add_of_doubling_bounds (D : ℕ) (f : ℕ → ℝ) (A δ : ℝ) (hA : 0 ≤ A) (hδ : 0 < δ)
    (h1 : ∀ᶠ n : ℕ in atTop, |f (2 * n) - 2 ^ D * f n| ≤ δ * (n : ℝ) ^ (D + 1))
    (h2 : ∀ᶠ n : ℕ in atTop, |f (n + 1) - f n| ≤ δ * (n : ℝ) ^ (D + 1))
    (hf : ∀ᶠ n : ℕ in atTop, |f n| ≤ A * (n : ℝ) ^ (D + 1)) :
    ∀ᶠ n : ℕ in atTop, |f n| ≤ (A / 2 + 2 * δ) * (n : ℝ) ^ (D + 1) := by
  obtain ⟨N1, hN1⟩ := eventually_atTop.1 h1
  obtain ⟨N2, hN2⟩ := eventually_atTop.1 h2
  obtain ⟨N3, hN3⟩ := eventually_atTop.1 hf
  have hp : (1 : ℝ) ≤ 2 ^ D := one_le_pow₀ (by norm_num)
  have hp0 : (0 : ℝ) < 2 ^ D := by positivity

  have hev : ∀ n : ℕ, N1 + N2 + N3 ≤ n →
      |f (2 * n)| ≤ 2 ^ D * A * (n : ℝ) ^ (D + 1) + δ * (n : ℝ) ^ (D + 1) := by
    intro n hn
    have e1 := hN1 n (by omega)
    have e3 := hN3 n (by omega)
    have h0 := abs_sub_abs_le_abs_sub (f (2 * n)) (2 ^ D * f n)
    rw [abs_mul, abs_of_pos hp0] at h0
    have hpA : 2 ^ D * |f n| ≤ 2 ^ D * (A * (n : ℝ) ^ (D + 1)) :=
      mul_le_mul_of_nonneg_left e3 hp0.le
    nlinarith
  have hcast : ∀ n : ℕ, (((2 * n : ℕ) : ℝ)) ^ (D + 1) = 2 * 2 ^ D * (n : ℝ) ^ (D + 1) := by
    intro n
    push_cast
    rw [mul_pow, pow_succ]
    ring
  refine eventually_atTop.2 ⟨2 * (N1 + N2 + N3) + 1, fun m hm => ?_⟩
  obtain ⟨n, rfl | rfl⟩ := Nat.even_or_odd' m
  · have hn : N1 + N2 + N3 ≤ n := by omega
    have hx : (0 : ℝ) ≤ (n : ℝ) ^ (D + 1) := by positivity
    have e := hev n hn
    rw [hcast]
    have hδx : δ * (n : ℝ) ^ (D + 1) * 1 ≤ δ * (n : ℝ) ^ (D + 1) * 2 ^ D :=
      mul_le_mul_of_nonneg_left hp (mul_nonneg hδ.le hx)
    nlinarith
  · have hn : N1 + N2 + N3 ≤ n := by omega
    have hx : (0 : ℝ) ≤ (n : ℝ) ^ (D + 1) := by positivity
    have e := hev n hn
    have e2 := hN2 (2 * n) (by omega)
    rw [hcast] at e2
    have h0 := abs_sub_abs_le_abs_sub (f (2 * n + 1)) (f (2 * n))
    have hmono : (((2 * n : ℕ) : ℝ)) ^ (D + 1) ≤ (((2 * n + 1 : ℕ) : ℝ)) ^ (D + 1) := by
      apply pow_le_pow_left₀ (by positivity)
      exact_mod_cast Nat.le_succ _
    rw [hcast] at hmono
    have hco : 0 ≤ A / 2 + 2 * δ := by positivity
    have h3 := mul_le_mul_of_nonneg_left hmono hco
    have hδx : δ * (n : ℝ) ^ (D + 1) * 1 ≤ δ * (n : ℝ) ^ (D + 1) * 2 ^ D :=
      mul_le_mul_of_nonneg_left hp (mul_nonneg hδ.le hx)
    nlinarith
private theorem isLittleO_pow_of_doubling_and_increment_bounds (D : ℕ) (f : ℕ → ℝ) (C : ℝ)
    (hC : ∀ n : ℕ, |f n| ≤ C * (n : ℝ) ^ (D + 1))
    (h1 : ∀ δ > 0, ∀ᶠ n : ℕ in atTop, |f (2 * n) - 2 ^ D * f n| ≤ δ * (n : ℝ) ^ (D + 1))
    (h2 : ∀ δ > 0, ∀ᶠ n : ℕ in atTop, |f (n + 1) - f n| ≤ δ * (n : ℝ) ^ (D + 1)) :
    f =o[atTop] fun n : ℕ => (n : ℝ) ^ (D + 1) := by
  have hC' : ∀ n : ℕ, |f n| ≤ |C| * (n : ℝ) ^ (D + 1) := fun n =>
    (hC n).trans (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  have key : ∀ k : ℕ, ∀ᶠ n : ℕ in atTop,
      |f n| ≤ (|C| / 2 ^ k + 2 * (c / 3)) * (n : ℝ) ^ (D + 1) := by
    intro k
    induction k with
    | zero =>
      refine Eventually.of_forall fun n => (hC' n).trans
        (mul_le_mul_of_nonneg_right ?_ (by positivity))
      rw [pow_zero, div_one]
      linarith
    | succ k ih =>
      have := eventually_abs_le_half_add_of_doubling_bounds D f _ (c / 3 / 2) (by positivity) (by positivity)
        (h1 _ (by positivity)) (h2 _ (by positivity)) ih
      refine this.mono fun n hn => hn.trans (le_of_eq ?_)
      rw [pow_succ]
      ring
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (|C| * 3 / c) (by norm_num : (1 : ℝ) < 2)
  have h2k : (0 : ℝ) < 2 ^ k := by positivity
  rw [div_lt_iff₀ hc] at hk
  have hsmall : |C| / 2 ^ k ≤ c / 3 := by
    rw [div_le_iff₀ h2k]
    linarith
  refine (key k).mono fun n hn => ?_
  rw [Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ (D + 1))]
  refine hn.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  linarith
end ReciprocityTheory.GeometryOfNumbersTheory
end

set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.GeometryOfNumbersTheory
open Filter Topology Asymptotics
namespace ReciprocityTheory.GeometryOfNumbersTheory
theorem _root_.solution (D : ℕ) (hh : ℝ)
    (hver : (fun n => hsDefect D (fun m => chiP D (2 * m)) (2 ^ (D + 1) * hh) n -
      2 ^ D * hsDefect D (chiP D) hh n) =o[atTop] fun n : ℕ => (n : ℝ) ^ (D + 1)) :
    hsDefect D (chiP D) hh =o[atTop] fun n : ℕ => (n : ℝ) ^ (D + 1) := by
  obtain ⟨C, hC⟩ := hilbertSamuelDefect_projectiveSpace_abs_le D hh
  refine isLittleO_pow_of_doubling_and_increment_bounds D _ C hC (fun δ hδ => ?_) (fun δ hδ => ?_)
  · refine (hver.def hδ).mono fun n hn => ?_
    rwa [Real.norm_eq_abs, Real.norm_eq_abs, hsDefect_two_mul,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ (D + 1))] at hn
  · refine ((hilbertSamuelDefect_projectiveSpace_succ_sub_isLittleO D hh).def hδ).mono fun n hn => ?_
    rwa [Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ (D + 1))] at hn
end ReciprocityTheory.GeometryOfNumbersTheory
