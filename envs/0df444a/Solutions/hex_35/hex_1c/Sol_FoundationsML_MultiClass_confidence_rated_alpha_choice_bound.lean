-- Prove2me | solution 1 for FoundationsML.MultiClass.confidence_rated_alpha_choice_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T15:01:01.996053+00:00
-- url     : https://prove2.me/submissions/9f3e8b54-3ed8-427e-b08f-ba8b73d53061

import Mathlib

theorem solution (m : ℕ) (D u : Fin m → ℝ) (hD0 : ∀ i, 0 ≤ D i) (hD1 : ∑ i, D i = 1)
    (hu : ∀ i, u i ∈ Set.Icc (-1 : ℝ) 1) :
    (∀ a : ℝ, ∑ i, D i * Real.exp (-(a * u i)) ≤
      ∑ i, D i * ((1 + u i) / 2 * Real.exp (-a) + (1 - u i) / 2 * Real.exp a)) ∧
    (|∑ i, D i * u i| < 1 →
      ∑ i, D i * Real.exp (-(1 / 2 * Real.log ((1 + ∑ i, D i * u i) / (1 - ∑ i, D i * u i)) * u i)) ≤
        Real.sqrt (1 - (∑ i, D i * u i) ^ 2)) := by
  -- Eq. (4): convexity of x ↦ e^{-a x}
  have hconv : ∀ a : ℝ, ∀ x ∈ Set.Icc (-1 : ℝ) 1,
      Real.exp (-(a * x)) ≤ (1 + x) / 2 * Real.exp (-a) + (1 - x) / 2 * Real.exp a := by
    intro a x hx
    obtain ⟨hx0, hx1⟩ := hx
    have := convexOn_exp.2 (Set.mem_univ (-a)) (Set.mem_univ a)
      (show (0:ℝ) ≤ (1 + x) / 2 by linarith) (show (0:ℝ) ≤ (1 - x) / 2 by linarith) (by ring)
    simp only [smul_eq_mul] at this
    have e : (1 + x) / 2 * -a + (1 - x) / 2 * a = -(a * x) := by ring
    rw [e] at this
    exact this
  have h4 : ∀ a : ℝ, ∑ i, D i * Real.exp (-(a * u i)) ≤
      ∑ i, D i * ((1 + u i) / 2 * Real.exp (-a) + (1 - u i) / 2 * Real.exp a) :=
    fun a => Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hconv a (u i) (hu i)) (hD0 i)
  refine ⟨h4, ?_⟩
  intro hr
  set r := ∑ i, D i * u i with hrdef
  obtain ⟨hr0, hr1⟩ := abs_lt.1 hr
  have hp : 0 < 1 + r := by linarith
  have hq : 0 < 1 - r := by linarith
  set a := 1 / 2 * Real.log ((1 + r) / (1 - r)) with ha
  -- the right side of (4) collapses
  have hrhs : ∑ i, D i * ((1 + u i) / 2 * Real.exp (-a) + (1 - u i) / 2 * Real.exp a) =
      (1 + r) / 2 * Real.exp (-a) + (1 - r) / 2 * Real.exp a := by
    have e : ∀ i, D i * ((1 + u i) / 2 * Real.exp (-a) + (1 - u i) / 2 * Real.exp a) =
        D i * (Real.exp (-a) + Real.exp a) / 2 + D i * u i * (Real.exp (-a) - Real.exp a) / 2 := by
      intro i; ring
    simp_rw [e]
    rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_div, ← Finset.sum_mul,
      ← Finset.sum_mul, hD1, ← hrdef]
    ring
  -- e^a = √((1+r)/(1-r))
  set s := Real.exp a with hs
  have hspos : 0 < s := Real.exp_pos _
  have hs2 : s ^ 2 = (1 + r) / (1 - r) := by
    rw [hs, ← Real.exp_nat_mul, ha]
    push_cast
    rw [show (2:ℝ) * (1 / 2 * Real.log ((1 + r) / (1 - r))) = Real.log ((1 + r) / (1 - r)) by ring,
      Real.exp_log (by positivity)]
  have hinv : Real.exp (-a) = s⁻¹ := by rw [hs, Real.exp_neg]
  have hval : (1 + r) / 2 * Real.exp (-a) + (1 - r) / 2 * Real.exp a = (1 + r) / s := by
    rw [hinv]
    field_simp
    have : (1 - r) * s ^ 2 = 1 + r := by rw [hs2]; field_simp
    nlinarith [this]
  have hfin : (1 + r) / s = Real.sqrt (1 - r ^ 2) := by
    rw [eq_comm, Real.sqrt_eq_iff_mul_self_eq (by nlinarith) (by positivity)]
    field_simp
    have : (1 - r) * s ^ 2 = 1 + r := by rw [hs2]; field_simp
    nlinarith [this]
  calc ∑ i, D i * Real.exp (-(a * u i))
      ≤ ∑ i, D i * ((1 + u i) / 2 * Real.exp (-a) + (1 - u i) / 2 * Real.exp a) := h4 a
    _ = Real.sqrt (1 - r ^ 2) := by rw [hrhs, hval, hfin]
