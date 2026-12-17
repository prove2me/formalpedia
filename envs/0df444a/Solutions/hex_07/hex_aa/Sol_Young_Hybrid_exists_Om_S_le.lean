-- Prove2me | solution 1 for Young.Hybrid.exists_Om_S_le
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T17:33:40.548483+00:00
-- url     : https://prove2.me/submissions/5d5eb13f-3851-421a-95b2-216215485f13

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Definitions.hex_20.hex_86.Def_EH_LargeSieve
import Definitions.hex_77.hex_1b.Def_Young_Hybrid_Averaging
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
import Definitions.hex_b0.hex_b8.Def_Young_Hybrid_MainDBil
import Definitions.hex_a3.hex_97.Def_Young_Hybrid_MainKey
import Definitions.hex_83.hex_e8.Def_Young_Hybrid_MainOm
import Definitions.hex_31.hex_d4.Def_Young_Hybrid_MainPair
import Definitions.hex_9f.hex_37.Def_Young_Hybrid_MainReduce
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
import Definitions.hex_0f.hex_86.Def_Young_Hybrid_SInftyCount
import Definitions.hex_32.hex_fa.Def_Young_Hybrid_SInftyDetect
import Definitions.hex_64.hex_d3.Def_Young_Hybrid_SInftyDual
import Definitions.hex_70.hex_57.Def_Young_Hybrid_SInftyFam
import Definitions.hex_85.hex_5f.Def_Young_Hybrid_SInftyLine
import Definitions.hex_b2.hex_96.Def_Young_Hybrid_SInftyMainShift
import Definitions.hex_14.hex_90.Def_Young_Hybrid_SInftyNear
import Definitions.hex_45.hex_21.Def_Young_Hybrid_SInftyPieces
import Definitions.hex_04.hex_fe.Def_Young_Hybrid_SInftyPrim
import Definitions.hex_f8.hex_1c.Def_Young_Hybrid_SInftyReduce
import Definitions.hex_7b.hex_d0.Def_Young_Hybrid_SInftySep
import Definitions.hex_c1.hex_e6.Def_Young_Hybrid_SInftyTotal
import Definitions.hex_26.hex_94.Def_Young_Hybrid_Separation
import Definitions.hex_8b.hex_34.Def_Young_Hybrid_ShiftT
import Definitions.hex_c9.hex_de.Def_Young_Hybrid_SmoothCount
import Definitions.hex_f1.hex_dd.Def_Young_Hybrid_SmoothWeight
import Definitions.hex_cb.hex_ee.Def_Young_Hybrid_Statement
import Definitions.hex_2a.hex_85.Def_Young_Hybrid_Trivial
import Definitions.hex_0f.hex_74.Def_Young_Hybrid_WHatDecay
import Definitions.hex_42.hex_25.Def_Young_Hybrid_WeightBil
import Definitions.hex_f6.hex_ea.Def_Young_Hybrid_ZSeries
import Theorems.hex_9a.hex_e8.Thm_Young_Hybrid_clog_add_one_le
import Theorems.hex_30.hex_e3.Thm_Young_Hybrid_div_totient_le_rpow
import Theorems.hex_6f.hex_ac.Thm_Young_Hybrid_exists_Om_piece_le
import Theorems.hex_60.hex_5d.Thm_Young_Hybrid_formK_eq_zero_of_small
import Theorems.hex_e4.hex_97.Thm_Young_Hybrid_mem_allPrim
import Theorems.hex_83.hex_b0.Thm_Young_Hybrid_sum_sepCoeff_le
import Mathlib

set_option maxHeartbeats 1600000

/-!
# The sum `S^{(0)}_{∞,2}` (blueprint, Section 5.5)

The weight `R_Ω(g; m₁, m₂)` is expanded into pieces `(d, r₀, j, i, S, χ)` exactly as the near
pieces of `S_∞`, at `s = 1`, with the conductor weight
`κ_Ω(c) = 1[(c, kg) = 1] 1[4·2^j/(kQ) < r₀c ≤ Y/g] ν_c(1)/φ(c)`.
-/

open Finset Complex ArithmeticFunction
open scoped ComplexConjugate ArithmeticFunction.Moebius

namespace Young.Hybrid















open scoped Classical in
theorem kapOm_ne_zero {Q Y : ℝ} {k g r j c : ℕ} (h : kapOm Q Y k g r j c ≠ 0) :
    Nat.Coprime c (k * g) ∧ 4 * 2 ^ j / (k * Q) < ((r * c : ℕ) : ℝ) ∧
      ((r * c : ℕ) : ℝ) ≤ Y / g := by
  unfold kapOm at h
  by_contra h'
  exact h (if_neg h')












open scoped Classical in
theorem kapOm_eq_zero_of_lt {Q Y : ℝ} {k g r j c : ℕ} (hg : 1 ≤ g) (hc : 1 ≤ c) (hr : Y < r) :
    kapOm Q Y k g r j c = 0 := by
  by_contra h
  have h2 := (kapOm_ne_zero h).2.2
  push_cast at h2
  have hg' : (1 : ℝ) ≤ g := by exact_mod_cast hg
  have hc' : (1 : ℝ) ≤ c := by exact_mod_cast hc
  have h3 : (r : ℝ) * c * g ≤ Y := by rwa [le_div_iff₀ (by linarith)] at h2
  have h4 : (r : ℝ) ≤ r * c := le_mul_of_one_le_right (by positivity) hc'
  have h5 : (r : ℝ) * c ≤ r * c * g := le_mul_of_one_le_right (by positivity) hg'
  linarith







end Young.Hybrid



set_option maxHeartbeats 1600000
open Finset Complex ArithmeticFunction
open scoped ComplexConjugate ArithmeticFunction.Moebius
open Young
open Young.Hybrid

open scoped Classical in
/-- **One `(i, d, r₀, j)` block of the `Ω` form**, summed over `S`. -/
theorem solution {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (w : YWeight) (T Bw : ℝ), 2 ≤ T → (∀ x, w.w x ≤ Bw) →
    ∀ (Q Y : ℝ) (k g d r i j : ℕ), 0 < Q → 1 ≤ Y → 1 ≤ k → d ∣ g → 1 ≤ g → 1 ≤ r →
    ∀ (N : ℝ) (A : ℕ × ℕ → ℂ) (B₀ : ℕ) (D₀ Kc n₁ n₂ : ℝ), 1 ≤ N → 0 < n₁ → 0 < n₂ →
    BoxSupp A n₁ n₂ → ⌊Y⌋₊ ≤ B₀ → 0 ≤ D₀ →
    4 * Y ^ 2 * k * T * (T * k * Q * Y / (g * (n₁ * n₂)) + 7) ≤ Kc →
    (∀ (X R U : ℝ) (ℓ : ℕ), 1 ≤ X → 1 ≤ R → 1 ≤ U → 1 ≤ ℓ → X ≤ g → X * R ^ 2 * ℓ * U ≤ Kc →
      YoungBound allΘ R ℓ U N (D₀ / X)) →
    ‖∑ S ∈ (primeBox (k * g) N).powerset,
        (μ d : ℂ) * (if ∀ p, p.Prime → p ∣ r → p ∣ k * g then 1 else 0) * (∏ p ∈ S, sepF 1 p) *
          ∑ x ∈ allPrim B₀, kapOm Q Y k g r j x.1 *
            formK w T N (d * k * r) (2 ^ i / 2) (2 ^ j / 2) (sepCoeff A (k * g) S 1)
              (sepCoeff' A (k * g) S 1) x‖ ≤
      if (∀ p, p.Prime → p ∣ r → p ∣ k * g) ∧ (r : ℝ) ≤ Y then
        C * Bw * (g * k * Y) ^ ε * Y ^ (3 * ε) * (k * g * N) ^ (3 * ε) * (D₀ / (k * Y)) *
          max 1 (Y * T * k * Q / (4 * g * (n₁ * n₂))) * ∑ u ∈ pairs N, ‖A u‖ ^ 2
      else 0 := by
  obtain ⟨Cp, hCp, hpiece⟩ := exists_Om_piece_le hε hε1
  obtain ⟨K₁, hK₁, h₁⟩ := div_totient_le_rpow hε hε1
  obtain ⟨K₄, hK₄, h₄⟩ := clog_add_one_le hε
  obtain ⟨K₃, hK₃, h₃⟩ := sum_sepCoeff_le hε
  refine ⟨Cp * K₁ * K₄ * K₃, by positivity, ?_⟩
  intro w T Bw hT hB Q Y k g d r i j hQ hY hk hd hg hr N A B₀ D₀ Kc n₁ n₂ hN hn₁ hn₂ hA hYB hD₀
    hKc hΔ
  have hN0 : (0 : ℝ) ≤ N := by linarith
  have hBw : 0 ≤ Bw := (w.nonneg 0).trans (hB 0)
  have hd0 : d ≠ 0 := by rintro rfl; rw [zero_dvd_iff] at hd; omega
  have hd1 : 1 ≤ d := Nat.one_le_iff_ne_zero.2 hd0
  have hdg : d ≤ g := Nat.le_of_dvd (by omega) hd
  have hY0 : (0 : ℝ) < Y := by linarith
  have hg' : (1 : ℝ) ≤ g := by exact_mod_cast hg
  set W₀ : ℝ := max 1 (Y * T * k * Q / (4 * g * (n₁ * n₂))) with hW₀
  have hW₀1 : 1 ≤ W₀ := le_max_left _ _
  have hSA0 : 0 ≤ ∑ u ∈ pairs N, ‖A u‖ ^ 2 := by positivity
  have hRHS0 : 0 ≤ Cp * K₁ * K₄ * K₃ * Bw * (g * k * Y) ^ ε * Y ^ (3 * ε) *
      (k * g * N) ^ (3 * ε) * (D₀ / (k * Y)) * W₀ * ∑ u ∈ pairs N, ‖A u‖ ^ 2 := by positivity
  by_cases hsm : ∀ p, p.Prime → p ∣ r → p ∣ k * g
  swap
  · rw [sum_eq_zero fun S _ ↦ by rw [if_neg hsm]; ring, norm_zero]
    split_ifs <;> simp [hRHS0]
  by_cases hrY : (r : ℝ) ≤ Y
  swap
  · rw [sum_eq_zero fun S _ ↦ ?_, norm_zero]
    · split_ifs <;> simp [hRHS0]
    rw [sum_eq_zero fun x hx ↦ ?_, mul_zero]
    rw [kapOm_eq_zero_of_lt hg (mem_allPrim.1 hx).1.1 (lt_of_not_ge hrY), zero_mul]
  rw [if_pos (And.intro hsm hrY)]
  set Mk : ℝ := (2 : ℝ) ^ i / 2 with hMk
  have hMk0 : 0 < Mk := by positivity
  by_cases hsmall : 2 * Mk ≤ n₁ * n₂
  · rw [sum_eq_zero fun S _ ↦ ?_, norm_zero]
    · exact hRHS0
    rw [sum_eq_zero fun x _ ↦ ?_, mul_zero]
    rw [formK_eq_zero_of_small w T N _ hMk0 (by positivity) hn₁ hn₂ hA hsmall, mul_zero]
  push_neg at hsmall
  have hKc' : 4 * Y ^ 2 * k * T * (T * k * Q * Y / (2 * g * Mk) + 7) ≤ Kc := by
    refine le_trans ?_ hKc
    have : T * k * Q * Y / (2 * g * Mk) ≤ T * k * Q * Y / (g * (n₁ * n₂)) := by
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      have : (g : ℝ) * (n₁ * n₂) ≤ g * (2 * Mk) := mul_le_mul_of_nonneg_left hsmall.le (by positivity)
      linarith
    have : 0 ≤ 4 * Y ^ 2 * k * T := by positivity
    gcongr
  have hWi : max 1 (Y * T * k * Q / (8 * g * Mk)) ≤ W₀ := by
    refine max_le_max le_rfl ?_
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    have : 4 * g * (n₁ * n₂) ≤ 4 * g * (2 * Mk) :=
      mul_le_mul_of_nonneg_left hsmall.le (by positivity)
    linarith
  have hkg : k * g ≠ 0 := by positivity
  set P : ℝ := K₁ * (g * k * Y) ^ ε * (K₄ * Y ^ ε) * (Cp * Bw * Y ^ (2 * ε) * (D₀ / (k * Y)) * W₀) with hP
  have hP0 : 0 ≤ P := by positivity
  have hS : ∀ S ∈ (primeBox (k * g) N).powerset,
      ‖(μ d : ℂ) * (if ∀ p, p.Prime → p ∣ r → p ∣ k * g then 1 else 0) * (∏ p ∈ S, sepF 1 p) *
          ∑ x ∈ allPrim B₀, kapOm Q Y k g r j x.1 *
            formK w T N (d * k * r) (2 ^ i / 2) (2 ^ j / 2) (sepCoeff A (k * g) S 1)
              (sepCoeff' A (k * g) S 1) x‖ ≤
        P * (‖∏ p ∈ S, sepF 1 p‖ * ∑ u ∈ pairs N,
          (‖sepCoeff A (k * g) S 1 u‖ ^ 2 + ‖sepCoeff' A (k * g) S 1 u‖ ^ 2)) := by
    intro S _
    set SS := ∑ u ∈ pairs N, (‖sepCoeff A (k * g) S 1 u‖ ^ 2 + ‖sepCoeff' A (k * g) S 1 u‖ ^ 2)
    have hSS : SS = ∑ u ∈ pairs N, ‖sepCoeff A (k * g) S 1 u‖ ^ 2 +
        ∑ u ∈ pairs N, ‖sepCoeff' A (k * g) S 1 u‖ ^ 2 := sum_add_distrib
    have hp := hpiece w T Bw hT hB Q Y k g d r i j hQ hY hk hd hg hr hsm N (sepCoeff A (k * g) S 1)
      (sepCoeff' A (k * g) S 1) B₀ D₀ Kc hYB hD₀ hKc' hΔ
    rw [← hSS] at hp
    set Z := ‖∑ x ∈ allPrim B₀, kapOm Q Y k g r j x.1 *
      formK w T N (d * k * r) (2 ^ i / 2) (2 ^ j / 2) (sepCoeff A (k * g) S 1)
        (sepCoeff' A (k * g) S 1) x‖ with hZ
    have hℓ0 : d * k * r ≠ 0 := by positivity
    have hφ : (0 : ℝ) < (d * k * r).totient := Nat.cast_pos.2 (Nat.totient_pos.2 (by omega))
    have hSS0 : 0 ≤ SS := by positivity
    have hrd : (r : ℝ) * d / (d * k * r).totient ≤ K₁ * (g * k * Y) ^ ε := by
      have a := h₁ _ hℓ0
      have b : (r : ℝ) * d ≤ ((d * k * r : ℕ) : ℝ) := by
        push_cast
        have : (1 : ℝ) ≤ k := by exact_mod_cast hk
        have : (0 : ℝ) ≤ r * d := by positivity
        nlinarith
      have c : ((d * k * r : ℕ) : ℝ) ≤ g * k * Y := by
        push_cast
        have : (d : ℝ) ≤ g := by exact_mod_cast hdg
        have : (d : ℝ) * k ≤ g * k := by gcongr
        calc (d : ℝ) * k * r ≤ g * k * r := by gcongr
          _ ≤ g * k * Y := by gcongr
      calc (r : ℝ) * d / (d * k * r).totient ≤ ((d * k * r : ℕ) : ℝ) / (d * k * r).totient := by
            gcongr
        _ ≤ K₁ * ((d * k * r : ℕ) : ℝ) ^ ε := a
        _ ≤ K₁ * (g * k * Y) ^ ε := by gcongr
    have hrdk : (r : ℝ) * d / (d * k * r).totient ≤ K₁ * (g * k * Y) ^ ε / k := by
      have a := h₁ _ hℓ0
      have c : ((d * k * r : ℕ) : ℝ) ≤ g * k * Y := by
        push_cast
        have : (d : ℝ) ≤ g := by exact_mod_cast hdg
        have : (d : ℝ) * k ≤ g * k := by gcongr
        calc (d : ℝ) * k * r ≤ g * k * r := by gcongr
          _ ≤ g * k * Y := by gcongr
      have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
      have e : (r : ℝ) * d / (d * k * r).totient =
          ((d * k * r : ℕ) : ℝ) / (d * k * r).totient / k := by
        push_cast; field_simp
      rw [e]
      gcongr
      exact a.trans (by gcongr)
    have hcl : ((Nat.clog 2 ⌊Y / (g * r)⌋₊ + 1 : ℕ) : ℝ) ≤ K₄ * Y ^ ε := by
      have hY1 : 1 ≤ ⌊Y⌋₊ := Nat.le_floor (by simpa using hY)
      have m : Nat.clog 2 ⌊Y / (g * r)⌋₊ ≤ Nat.clog 2 ⌊Y⌋₊ := by
        refine Nat.clog_mono_right 2 (Nat.floor_mono (div_le_self hY0.le ?_))
        have : (1 : ℝ) ≤ r := by exact_mod_cast hr
        exact one_le_mul_of_one_le_of_one_le hg' this
      calc ((Nat.clog 2 ⌊Y / (g * r)⌋₊ + 1 : ℕ) : ℝ) ≤ ((Nat.clog 2 ⌊Y⌋₊ + 1 : ℕ) : ℝ) := by
            exact_mod_cast Nat.succ_le_succ m
        _ ≤ K₄ * (⌊Y⌋₊ : ℝ) ^ ε := h₄ _ hY1
        _ ≤ K₄ * Y ^ ε := by gcongr; exact Nat.floor_le hY0.le
    have hZb : Z ≤ (r * d / (d * k * r).totient) * ((Nat.clog 2 ⌊Y / (g * r)⌋₊ + 1 : ℕ) : ℝ) *
        (Cp * Bw * Y ^ (2 * ε) * (D₀ / Y) * max 1 (Y * T * k * Q / (8 * g * Mk))) * SS := by
      calc Z = ((d * k * r).totient : ℝ)⁻¹ * (((d * k * r).totient : ℝ) * Z) := by field_simp
        _ ≤ ((d * k * r).totient : ℝ)⁻¹ * (((Nat.clog 2 ⌊Y / (g * r)⌋₊ + 1 : ℕ) : ℝ) *
            (Cp * Bw * (Y ^ (2 * ε) * D₀ * r * d / Y * max 1 (Y * T * k * Q / (8 * g * Mk))) * SS)) := by
            gcongr
        _ = _ := by field_simp
    have hZ' : Z ≤ P * SS := by
      refine hZb.trans ?_
      have : 0 ≤ (r : ℝ) * d / (d * k * r).totient := by positivity
      have : 0 ≤ Cp * Bw * Y ^ (2 * ε) * (D₀ / Y) * max 1 (Y * T * k * Q / (8 * g * Mk)) := by
        positivity
      calc (r * d / (d * k * r).totient) * ((Nat.clog 2 ⌊Y / (g * r)⌋₊ + 1 : ℕ) : ℝ) *
            (Cp * Bw * Y ^ (2 * ε) * (D₀ / Y) * max 1 (Y * T * k * Q / (8 * g * Mk))) * SS
          ≤ (K₁ * (g * k * Y) ^ ε / k) * (K₄ * Y ^ ε) *
            (Cp * Bw * Y ^ (2 * ε) * (D₀ / Y) * W₀) * SS := by
            gcongr
        _ = P * SS := by
            rw [hP]
            have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
            have hk0 : (k : ℝ) ≠ 0 := by positivity
            field_simp
    have hμ : ‖(μ d : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_intCast]; exact_mod_cast abs_moebius_le_one
    rw [if_pos hsm, mul_one, norm_mul, norm_mul]
    calc ‖(μ d : ℂ)‖ * ‖∏ p ∈ S, sepF 1 p‖ * Z ≤ 1 * ‖∏ p ∈ S, sepF 1 p‖ * (P * SS) := by gcongr
      _ = P * (‖∏ p ∈ S, sepF 1 p‖ * SS) := by ring
  refine (norm_sum_le _ _).trans ((sum_le_sum hS).trans ?_)
  rw [← mul_sum]
  have h3 := h₃ A (k * g) hkg N 1 (by simpa using hε1)
  have e : ((k * g : ℕ) : ℝ) * N = k * g * N := by push_cast; ring
  rw [e] at h3
  calc P * ∑ S ∈ (primeBox (k * g) N).powerset, ‖∏ p ∈ S, sepF 1 p‖ * ∑ u ∈ pairs N,
        (‖sepCoeff A (k * g) S 1 u‖ ^ 2 + ‖sepCoeff' A (k * g) S 1 u‖ ^ 2)
      ≤ P * (K₃ * (k * g * N) ^ (3 * ε) * ∑ u ∈ pairs N, ‖A u‖ ^ 2) := by gcongr
    _ = _ := by
      rw [hP]
      have hY3 : Y ^ (3 * ε) = Y ^ ε * Y ^ (2 * ε) := by
        rw [← Real.rpow_add hY0]; ring_nf
      rw [hY3]; ring
