-- Prove2me | solution 1 for ChoresWMMS.alpha_fixed_rho_minimum
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T03:29:11.80254+00:00
-- url     : https://prove2.me/submissions/15ab53bd-4bd5-4dea-b626-86e9ad4d114c

import Mathlib

open Real

namespace ChoresWMMS.AFR

lemma phi_strict {ℓ a b : ℝ} (hℓ : 1 < ℓ) (ha : 1 ≤ a) (hab : a < b) :
    a * ℓ - 2 - Real.log a < b * ℓ - 2 - Real.log b := by
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := by linarith
  have hl : Real.log b - Real.log a ≤ b / a - 1 := by
    rw [← Real.log_div hb0.ne' ha0.ne']
    exact Real.log_le_sub_one_of_pos (div_pos hb0 ha0)
  have h2 : b / a - 1 ≤ b - a := by
    rw [div_sub_one ha0.ne', div_le_iff₀ ha0]
    nlinarith
  nlinarith

end ChoresWMMS.AFR

open ChoresWMMS.AFR

theorem solution (ρ : ℝ) (h1 : 1 < ρ) (h2 : ρ < Real.exp 1) :
    ∃ x0 : ℝ, 1 < x0 ∧ x0 * (1 + Real.log ρ) = 2 + Real.log x0 ∧
      (∀ y : ℝ, 1 < y → y * (1 + Real.log ρ) = 2 + Real.log y → y = x0) ∧
      ρ + (1 + Real.log (ρ * x0 / ρ)) / ((1 + Real.log ρ) / ρ - 1 / (ρ * x0)) = ρ * (1 + x0) ∧
      ∀ x : ℝ, 1 < x →
        ρ * (1 + x0) ≤ ρ + (1 + Real.log (ρ * x / ρ)) / ((1 + Real.log ρ) / ρ - 1 / (ρ * x)) := by
  set ℓ := 1 + Real.log ρ with hℓdef
  have hlogρ : 0 < Real.log ρ := Real.log_pos h1
  have hlogρ1 : Real.log ρ < 1 := by
    rw [Real.log_lt_iff_lt_exp (by linarith)]; exact h2
  have hℓ1 : 1 < ℓ := by linarith
  have hℓ2 : ℓ < 2 := by linarith
  have hρ0 : 0 < ρ := by linarith
  -- intermediate value
  set X := 3 / (ℓ - 1) with hX
  have hX1 : 3 < X := by
    rw [hX, lt_div_iff₀ (by linarith)]; nlinarith
  have hcont : ContinuousOn (fun x => x * ℓ - 2 - Real.log x) (Set.Icc 1 X) := by
    apply ContinuousOn.sub (by fun_prop)
    exact Real.continuousOn_log.mono (fun x hx => by
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff]; have := hx.1; linarith)
  have hphiX : 0 < X * ℓ - 2 - Real.log X := by
    have hlx : Real.log X ≤ X - 1 := Real.log_le_sub_one_of_pos (by linarith)
    have : X * (ℓ - 1) = 3 := by rw [hX]; field_simp [show ℓ - 1 ≠ 0 by linarith]
    nlinarith
  have hphi1 : 1 * ℓ - 2 - Real.log 1 < 0 := by rw [Real.log_one]; linarith
  obtain ⟨x0, hx0mem, hx0⟩ := intermediate_value_Icc (by linarith) hcont
    (show (0:ℝ) ∈ Set.Icc (1 * ℓ - 2 - Real.log 1) (X * ℓ - 2 - Real.log X) from ⟨hphi1.le, hphiX.le⟩)
  simp only at hx0
  have hx0gt : 1 < x0 := by
    rcases eq_or_lt_of_le hx0mem.1 with h | h
    · rw [← h] at hx0; linarith
    · exact h
  have hcrit : x0 * ℓ = 2 + Real.log x0 := by linarith
  have hx0pos : 0 < x0 := by linarith
  -- formula (31)
  have form : ∀ x : ℝ, 1 < x →
      ρ + (1 + Real.log (ρ * x / ρ)) / ((1 + Real.log ρ) / ρ - 1 / (ρ * x))
        = ρ * (1 + x * (1 + Real.log x) / (ℓ * x - 1)) := by
    intro x hx
    have hx0' : x ≠ 0 := by linarith
    have hk : ℓ * x - 1 ≠ 0 := by nlinarith
    have e1 : ρ * x / ρ = x := by field_simp
    have e2 : (1 + Real.log ρ) / ρ - 1 / (ρ * x) = (ℓ * x - 1) / (ρ * x) := by
      rw [hℓdef]; field_simp
    rw [e1, e2]
    field_simp
  have hk0 : ℓ * x0 - 1 = 1 + Real.log x0 := by linarith
  have hl0 : 0 < 1 + Real.log x0 := by have := Real.log_pos hx0gt; linarith
  refine ⟨x0, hx0gt, hcrit, ?_, ?_, ?_⟩
  · intro y hy hyc
    rcases lt_trichotomy y x0 with h | h | h
    · have := phi_strict hℓ1 hy.le h; linarith
    · exact h
    · have := phi_strict hℓ1 hx0gt.le h; linarith
  · rw [form x0 hx0gt, hk0]
    field_simp
  · intro x hx
    rw [form x hx]
    have hxpos : 0 < x := by linarith
    have hk : 0 < ℓ * x - 1 := by nlinarith
    -- psi(x) = x(1+ln x) - x0(ℓx - 1) ≥ 0
    have hlog : 1 - x0 / x ≤ Real.log (x / x0) := by
      have := Real.one_sub_inv_le_log_of_pos (div_pos hxpos hx0pos)
      rwa [inv_div] at this
    have hpsi : x0 * (ℓ * x - 1) ≤ x * (1 + Real.log x) := by
      rw [Real.log_div hxpos.ne' hx0pos.ne'] at hlog
      have hmul : x * (1 - x0 / x) ≤ x * (Real.log x - Real.log x0) :=
        mul_le_mul_of_nonneg_left hlog hxpos.le
      have : x * (1 - x0 / x) = x - x0 := by field_simp
      nlinarith
    have : x0 ≤ x * (1 + Real.log x) / (ℓ * x - 1) := by
      rw [le_div_iff₀ hk]; linarith
    nlinarith
