-- Prove2me | solution 1 for ChoresWMMS.optimal_loss_split
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T06:34:32.671043+00:00
-- url     : https://prove2.me/submissions/c43eb844-9f26-45eb-ad96-27c429c454ea

import Theorems.hex_36.hex_19.Thm_ChoresWMMS_optimal_parameters_value
import Theorems.hex_d4.hex_fe.Thm_ChoresWMMS_alpha_star_calculus

theorem solution (ρs rs : ℝ) (h1 : 1 < ρs) (h2 : ρs < rs)
    (hmin : ∀ ρ r : ℝ, 1 < ρ → ρ < r →
      ρs + (1 + Real.log (rs / ρs)) / ((1 + Real.log ρs) / ρs - 1 / rs) ≤
        ρ + (1 + Real.log (r / ρ)) / ((1 + Real.log ρ) / ρ - 1 / r)) :
    (1 + Real.log (rs / ρs)) / ((1 + Real.log ρs) / ρs - 1 / rs) = rs ∧
    (3.0218004310 : ℝ) < (1 + Real.log (rs / ρs)) / ((1 + Real.log ρs) / ρs - 1 / rs) ∧
    (1 + Real.log (rs / ρs)) / ((1 + Real.log ρs) / ρs - 1 / rs) < 3.0218004312 ∧
    (1.1024340960 : ℝ) < ρs ∧ ρs < 1.1024340961 := by
  obtain ⟨b1, b2, b3, b4⟩ := ChoresWMMS.optimal_parameters_value ρs rs h1 h2 hmin
  have hρpos : 0 < ρs := by linarith
  obtain ⟨x, hxdef⟩ : ∃ x, x = rs / ρs := ⟨_, rfl⟩
  have hrs : rs = ρs * x := by rw [hxdef]; field_simp
  have hx : 1 < x := by rw [hxdef, one_lt_div hρpos]; exact h2
  subst hrs
  obtain ⟨hcalc1, hcalc2, hcalc3, -, -⟩ := ChoresWMMS.alpha_star_calculus
  set φ := fun y : ℝ => y * (1 + Real.log y) / ((1 + Real.log ρs) * y - 1) with hφ
  have hloc : IsLocalMin φ x := by
    filter_upwards [Ioi_mem_nhds hx] with y hy
    have hy1 : (1 : ℝ) < y := hy
    have hm := hmin ρs (ρs * y) h1 (by nlinarith)
    rw [hcalc1 ρs x h1 hx, hcalc1 ρs y h1 hy1] at hm
    have : 1 + φ x ≤ 1 + φ y := le_of_mul_le_mul_left hm hρpos
    linarith
  have hd := hloc.hasDerivAt_eq_zero (hcalc2 ρs x h1 hx)
  have hlogρ : 0 < Real.log ρs := Real.log_pos h1
  have hden : (1 + Real.log ρs) * x - 1 ≠ 0 := by nlinarith
  rw [div_eq_zero_iff] at hd
  rcases hd with hd | hd
  · have hcrit : x * (1 + Real.log ρs) = 2 + Real.log x := by linarith
    have hβ := hcalc3 ρs x h1 hx hcrit
    rw [hβ]
    exact ⟨rfl, b3, b4, b1, b2⟩
  · exact absurd (pow_eq_zero_iff two_ne_zero |>.mp hd) hden
