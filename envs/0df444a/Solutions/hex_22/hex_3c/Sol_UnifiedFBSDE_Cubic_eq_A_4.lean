-- Prove2me | solution 1 for UnifiedFBSDE.Cubic.eq_A_4
-- status  : ACCEPTED   (prove)
-- author  : @ichxorya
-- created : 2026-12-17T20:24:57.742277+00:00
-- url     : https://prove2.me/submissions/070e0a50-d24c-4483-92ae-b838cbd99db6

import Mathlib
import Definitions.hex_5e.hex_61.Def_UnifiedFBSDE_Cubic_Setting

open UnifiedFBSDE.Cubic Set

theorem solution (c : Coeffs) (h : ℝ) (ha₃ : 0 < c.a₃)
    (hno : ∀ l : ℝ, h ≤ l → c.F l ≠ 0) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ y₁ : ℝ, y₁ < h ∧ ∀ y : ℝ, h ≤ y → ε * (y - y₁) ^ 3 ≤ c.F y := by
  set y1 := h - 1 with hy1
  set A := c.a₃ with hA
  set a1 := c.f₂ + c.b₁ + c.σ₁ * c.f₃
  set a2 := c.b₂ + c.f₃ * c.σ₂ + c.b₃ * c.σ₁
  set B := 3 * A * y1 + a2
  set C := 3 * A * y1 ^ 2 + 2 * a2 * y1 + a1
  set D := c.F y1
  set G : ℝ → ℝ := fun u => A * u ^ 3 + B * u ^ 2 + C * u + D with hG
  have hexp : ∀ u, c.F (y1 + u) = G u := by
    intro u
    simp only [hG, B, C, D, a1, a2, hA, Coeffs.F, Coeffs.a₃]
    ring
  have hGc : Continuous G := by simp only [hG]; fun_prop
  set K := |B| + |C| + |D| with hK
  have hK0 : 0 ≤ K := by positivity
  have hbig : ∀ u, 1 ≤ u → A * u ^ 3 - K * u ^ 2 ≤ G u := by
    intro u hu
    have hu2 : u ≤ u ^ 2 := by nlinarith
    have h1 : -(|B| * u ^ 2) ≤ B * u ^ 2 := by
      have := neg_abs_le B; nlinarith [sq_nonneg u]
    have h2 : -(|C| * u ^ 2) ≤ C * u := by
      have := neg_abs_le C
      have : -(|C| * u) ≤ C * u := by nlinarith [abs_nonneg C]
      nlinarith [abs_nonneg C]
    have h3 : -(|D| * u ^ 2) ≤ D := by
      have := neg_abs_le D
      have : 1 ≤ u ^ 2 := by nlinarith
      nlinarith [abs_nonneg D]
    simp only [hG, hK]
    nlinarith
  set U := max 1 (2 * K / A) with hU
  have hU1 : 1 ≤ U := le_max_left _ _
  have hlarge : ∀ u, U ≤ u → A / 2 * u ^ 3 ≤ G u := by
    intro u hu
    have hu1 : 1 ≤ u := le_trans hU1 hu
    have h1 := hbig u hu1
    have h2 : 2 * K / A ≤ u := le_trans (le_max_right _ _) hu
    have h3 : K ≤ A * u / 2 := by
      rw [div_le_iff₀ ha₃] at h2; linarith
    have h4 : K * u ^ 2 ≤ A * u / 2 * u ^ 2 := mul_le_mul_of_nonneg_right h3 (sq_nonneg u)
    nlinarith
  -- positivity of G on [1, ∞)
  have hpos : ∀ u, 1 ≤ u → 0 < G u := by
    intro u0 hu0
    by_contra hc
    push Not at hc
    set u2 := max u0 U + 1
    have hu2 : U ≤ u2 := by simp only [u2]; linarith [le_max_right u0 U]
    have hG2 : 0 < G u2 := by
      have h1 := hlarge u2 hu2
      have h2 : 0 < u2 := by linarith
      have h3 : 0 < A / 2 * u2 ^ 3 := by positivity
      linarith
    have hle : u0 ≤ u2 := by simp only [u2]; linarith [le_max_left u0 U]
    obtain ⟨u, hu, hGu⟩ := intermediate_value_Icc hle hGc.continuousOn ⟨hc, hG2.le⟩
    apply hno (y1 + u) (by rw [hy1]; linarith [hu.1])
    rw [hexp]; exact hGu
  -- minimum on [1, U]
  obtain ⟨um, hum, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hU1) hGc.continuousOn
  set m := G um
  have hm : 0 < m := hpos um hum.1
  have hUpos : 0 < U := by linarith
  set ε := min (A / 2) (m / U ^ 3)
  have hε : 0 < ε := lt_min (by linarith) (by positivity)
  refine ⟨ε, hε, y1, by rw [hy1]; linarith, fun y hy => ?_⟩
  have hu : 1 ≤ y - y1 := by rw [hy1]; linarith
  have e : c.F y = G (y - y1) := by rw [← hexp]; congr 1; ring
  rw [e]
  set u := y - y1
  have hu0 : 0 ≤ u ^ 3 := by positivity
  rcases le_total U u with h1 | h1
  · have := hlarge u h1
    have : ε * u ^ 3 ≤ A / 2 * u ^ 3 := mul_le_mul_of_nonneg_right (min_le_left _ _) hu0
    linarith
  · have hmu : m ≤ G u := hmin ⟨hu, h1⟩
    have hu3 : u ^ 3 ≤ U ^ 3 := pow_le_pow_left₀ (by linarith) h1 3
    have : ε * u ^ 3 ≤ m / U ^ 3 * u ^ 3 := mul_le_mul_of_nonneg_right (min_le_right _ _) hu0
    have : m / U ^ 3 * u ^ 3 ≤ m / U ^ 3 * U ^ 3 :=
      mul_le_mul_of_nonneg_left hu3 (by positivity)
    have : m / U ^ 3 * U ^ 3 = m := by field_simp
    linarith
