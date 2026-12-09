-- Prove2me | solution 1 for Helfgott.errZ_consts_book
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-09T13:24:38.568698+00:00
-- url     : https://prove2.me/submissions/fd714b16-320b-4d4e-b030-2fa7f0d94d56

import Mathlib
import Definitions.hex_ec.hex_c5.Def_Helfgott_ZetaAPI
import Definitions.hex_b9.hex_b1.Def_Helfgott_ZetaConsts

open Complex MeasureTheory Set Filter Topology Metric
open scoped Real
open Helfgott

theorem thetaD_pos (δ : ℝ) : 0 < thetaD δ := by unfold thetaD; positivity

theorem BPz2c_gt (T : ℝ) : 0.355 < BPz2c T := by
  unfold BPz2c
  have h1 : (1 : ℝ) ≤ (1.25 * (|T| + 11)) ^ 9 := one_le_pow₀ (by nlinarith [abs_nonneg T])
  have h2 : (0 : ℝ) ≤ 20 * (|T| + 22) ^ 3 * (1.25 * (|T| + 11)) ^ 2 := by positivity
  have h3 : (0 : ℝ) ≤ 9200 * (|T| + 22) := by nlinarith [abs_nonneg T]
  have h4 := mul_le_mul_of_nonneg_left h1 h3
  have h5 : (0.355 : ℝ) < 9200 * (|T| + 22) := by nlinarith [abs_nonneg T]
  linarith

theorem BPz2c_log_pos (T : ℝ) : 0 < Real.log (BPz2c T / 0.355) := by
  have := BPz2c_gt T
  apply Real.log_pos
  rw [lt_div_iff₀ (by norm_num)]; linarith

theorem EB_nonneg {T0 : ℝ} (h : 0 ≤ T0) : 0 ≤ EB T0 := by unfold EB; positivity
theorem EA_nonneg (T0 δ : ℝ) : 0 ≤ EA T0 δ := by unfold EA; split_ifs <;> positivity

theorem le_mul_exp_sub {a b : ℝ} (ha : 0 < a) (_hab : a ≤ b) : b ≤ a * Real.exp ((b - a) / a) := by
  have := Real.add_one_le_exp ((b - a) / a)
  have e : a * ((b - a) / a + 1) = b := by field_simp; ring
  nlinarith

theorem gauss_sq_anti {u u' : ℝ} (hu : 10 ≤ u) (huu : u ≤ u') :
    u' ^ 2 * Real.exp (-0.1065 * u' ^ 2) ≤ u ^ 2 * Real.exp (-0.1065 * u ^ 2) := by
  have h1 : u' ^ 2 ≤ u ^ 2 * Real.exp ((u' ^ 2 - u ^ 2) / u ^ 2) :=
    le_mul_exp_sub (by positivity) (by nlinarith)
  have h2 : (u' ^ 2 - u ^ 2) / u ^ 2 ≤ 0.1065 * (u' ^ 2 - u ^ 2) := by
    rw [div_le_iff₀ (by positivity)]
    have hd : 0 ≤ u' ^ 2 - u ^ 2 := by nlinarith
    have hu2 : 100 ≤ u ^ 2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left hu2 hd]
  calc u' ^ 2 * Real.exp (-0.1065 * u' ^ 2)
      ≤ u ^ 2 * Real.exp (0.1065 * (u' ^ 2 - u ^ 2)) * Real.exp (-0.1065 * u' ^ 2) := by
        gcongr; exact h1.trans (by gcongr)
    _ = u ^ 2 * Real.exp (-0.1065 * u ^ 2) := by
        rw [mul_assoc, ← Real.exp_add]; ring_nf
theorem EA_mono {T0 δ r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) (hT : 10 * π * |δ| ≤ T0) :
    EA T0 (δ * r) ≤ EA T0 δ := by
  by_cases hδ : δ = 0
  · simp [EA, hδ]
  have hδr : δ * r ≠ 0 := mul_ne_zero hδ hr.ne'
  have hδ0 : 0 < |δ| := abs_pos.2 hδ
  unfold EA
  rw [if_neg hδr, if_neg hδ]
  have hP : 0 < π * |δ| := by positivity
  have hu : 10 ≤ T0 / (π * |δ|) := by rw [le_div_iff₀ hP]; linarith
  have huu : T0 / (π * |δ|) ≤ T0 / (π * |δ * r|) := by
    rw [abs_mul, abs_of_pos hr]
    have hT0 : 0 ≤ T0 := by have := Real.pi_pos; nlinarith
    apply div_le_div_of_nonneg_left hT0 (by positivity)
    nlinarith [Real.pi_pos]
  have := gauss_sq_anti hu huu
  rw [mul_assoc, mul_assoc]
  exact mul_le_mul_of_nonneg_left this (by norm_num)

theorem rhoA_mono {δ r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) : rhoA (δ * r) ≤ rhoA δ := by
  unfold rhoA
  apply Real.exp_le_exp.2
  rw [neg_le_neg_iff, abs_mul, abs_of_pos hr]
  apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
  have := Real.pi_pos
  have : |δ| * r ≤ |δ| := mul_le_of_le_one_right (abs_nonneg δ) hr1
  nlinarith

theorem inv_one_sub_mono {a b : ℝ} (hab : a ≤ b) (hb : b < 1) : 1 / (1 - a) ≤ 1 / (1 - b) :=
  one_div_le_one_div_of_le (by linarith) (by linarith)

theorem thetaD_anti {δ r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) : thetaD δ ≤ thetaD (δ * r) := by
  unfold thetaD
  apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
  rw [abs_mul, abs_of_pos hr]
  have : |δ| * r ≤ |δ| := mul_le_of_le_one_right (abs_nonneg δ) hr1
  linarith
theorem log_ratio_pos {r : ℝ} (hr : 0 < r) (hr10 : r < 10) : 0 < Real.log (10 / r) :=
  Real.log_pos (by rw [lt_div_iff₀ hr]; linarith)

theorem rhoB_lt_one : rhoB < 1 := by
  unfold rhoB; rw [Real.exp_lt_one_iff]; norm_num
theorem rhoA_lt_one (δ : ℝ) : rhoA δ < 1 := by
  unfold rhoA; rw [Real.exp_lt_one_iff]
  have : 0 < 1.93 * 4.4 / (π * (|δ| + 1)) := by positivity
  linarith

/-- **The sum over zeros**: for `χ` primitive, `χ ≠ 1`, GRH up to `T₀ ≥ max(10π|δ|, 50)`, `x ≥ 1` and
every `T`, `|Σ_{ρ ∈ zerosRect χ T} m_ρ G_δ(ρ) x^ρ| ≤ E₀ + E₁ √x + E₂ x`. -/
theorem E2c_mono_A {B : ℝ → ℝ} {κ T0 EB' EA1 EA2 ρB ρ1 ρ2 : ℝ} (hZ : 0 ≤ Z3c B T0)
    (hc : 0 ≤ c3c κ T0) (hEA1 : 0 ≤ EA1) (hEA : EA1 ≤ EA2) (_hρ10 : 0 ≤ ρ1) (hρ : ρ1 ≤ ρ2)
    (hρ2 : ρ2 < 1) : E2c B κ T0 EB' EA1 ρB ρ1 ≤ E2c B κ T0 EB' EA2 ρB ρ2 := by
  unfold E2c
  have h1 := inv_one_sub_mono hρ hρ2
  have h0 : 0 ≤ 1 / (1 - ρ1) := by rw [one_div]; exact inv_nonneg.2 (by linarith)
  have h2 : 1 / (1 - ρ1) ^ 2 ≤ 1 / (1 - ρ2) ^ 2 := by
    have := pow_le_pow_left₀ h0 h1 2
    rwa [div_pow, div_pow, one_pow] at this
  have hX : 2 * Z3c B T0 / (1 - ρ1) + 2 * c3c κ T0 / (1 - ρ1) ^ 2 ≤
      2 * Z3c B T0 / (1 - ρ2) + 2 * c3c κ T0 / (1 - ρ2) ^ 2 := by
    rw [div_eq_mul_one_div (2 * Z3c B T0), div_eq_mul_one_div (2 * c3c κ T0),
      div_eq_mul_one_div (2 * Z3c B T0) (1 - ρ2), div_eq_mul_one_div (2 * c3c κ T0) ((1 - ρ2) ^ 2)]
    gcongr
  have hX0 : 0 ≤ 2 * Z3c B T0 / (1 - ρ1) + 2 * c3c κ T0 / (1 - ρ1) ^ 2 := by
    have : 0 < 1 - ρ1 := by linarith
    positivity
  have := mul_le_mul hEA hX hX0 (hEA1.trans hEA)
  linarith

theorem E2z_mono_c {T0 δ r : ℝ} (hT0 : 0 < T0) (hr : 0 < r) (hr1 : r ≤ 1) (hT : 10 * π * |δ| ≤ T0) :
    E2c BPz2c 10 T0 (EB T0) (EA T0 (δ * r)) rhoB (rhoA (δ * r)) ≤
      E2c BPz2c 10 T0 (EB T0) (EA T0 δ) rhoB (rhoA δ) :=
  E2c_mono_A (div_nonneg (BPz2c_log_pos _).le (log_ratio_pos (by norm_num) (by norm_num)).le)
    (div_nonneg (div_nonneg (by norm_num) hT0.le) (log_ratio_pos (by norm_num) (by norm_num)).le)
    (EA_nonneg T0 _) (EA_mono hr hr1 hT) (Real.exp_pos _).le (rhoA_mono hr hr1) (rhoA_lt_one δ)

theorem Vzc_nonneg (δ : ℝ) : 0 ≤ Vzc δ := by
  unfold Vzc
  have := thetaD_pos δ
  have := Real.log_pos (by norm_num : (1:ℝ) < 2)
  positivity

theorem Vzc_mono {δ r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) : Vzc (δ * r) ≤ Vzc δ := by
  unfold Vzc
  have hθ := thetaD_anti (δ := δ) hr hr1
  have hθ0 := thetaD_pos δ
  have hl := Real.log_pos (by norm_num : (1:ℝ) < 2)
  gcongr

theorem E1c_nonneg (T0 : ℝ) : 0 ≤ E1c BPz2c T0 (2 * π * 0.6647) (2 * π * 0.1707) := by
  unfold E1c ZLc
  exact mul_nonneg (div_nonneg (BPz2c_log_pos _).le
    (log_ratio_pos (by norm_num) (by norm_num)).le) (by positivity)

theorem Z3c_nonneg : 0 ≤ Z3c BPz2c 0 :=
  div_nonneg (BPz2c_log_pos _).le (log_ratio_pos (by norm_num) (by norm_num)).le

theorem solution :
    (∀ {B : ℝ → ℝ} {κ T0 EB' EA1 EA2 ρB ρ1 ρ2 : ℝ},
      0 ≤ Z3c B T0 → 0 ≤ c3c κ T0 → 0 ≤ EA1 → EA1 ≤ EA2 → 0 ≤ ρ1 → ρ1 ≤ ρ2 → ρ2 < 1 →
        E2c B κ T0 EB' EA1 ρB ρ1 ≤ E2c B κ T0 EB' EA2 ρB ρ2) ∧
    (∀ {T0 δ r : ℝ}, 0 < T0 → 0 < r → r ≤ 1 → 10 * π * |δ| ≤ T0 →
        E2c BPz2c 10 T0 (EB T0) (EA T0 (δ * r)) rhoB (rhoA (δ * r)) ≤
        E2c BPz2c 10 T0 (EB T0) (EA T0 δ) rhoB (rhoA δ)) ∧
    (∀ δ : ℝ, 0 ≤ Vzc δ) ∧
    (∀ {δ r : ℝ}, 0 < r → r ≤ 1 → Vzc (δ * r) ≤ Vzc δ) ∧
    (∀ T0 : ℝ, 0 ≤ E1c BPz2c T0 (2 * π * 0.6647) (2 * π * 0.1707)) ∧
    (0 ≤ Z3c BPz2c 0) :=
  ⟨E2c_mono_A, (fun hT0 hr hr1 hT => E2z_mono_c hT0 hr hr1 hT),
   Vzc_nonneg, (fun hr hr1 => Vzc_mono hr hr1), E1c_nonneg, Z3c_nonneg⟩


