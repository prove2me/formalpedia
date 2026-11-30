-- Prove2me | solution 1 for AvramDividend.Classical.avram_locmoll_band_cell_cost_exact
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T07:52:49.620585+00:00
-- url     : https://prove2.me/submissions/cff8a3ad-d318-4f2d-88e4-9a4f5650f1c6

import Mathlib
import Theorems.hex_e5.hex_1c.Thm_AvramDividend_Classical_avram_locmoll_band_eligible_cell_mass
import Theorems.hex_47.hex_9c.Thm_AvramDividend_Classical_avram_locmoll_band_secant_cell_mass
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
open MeasureTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false
theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (x q : ℝ)
    (D : ℝ≥0 → Ω → ℝ) (hD : IsDividendStrategy 𝓕 D)
    (ω : Ω) (θ : ℝ≥0) (g : ℝ → ℝ)
    (l r : ℝ≥0) (hlr : l ≤ r) (hrθ : r ≤ θ)
    (hθ : (θ : ℝ≥0∞) ≤ ruinTime X x D ω) :
    let Q : ℝ → ℝ → ℝ := fun a b => if a = b then deriv g a else (g a - g b) / (a - b)
    let B : ℝ≥0 → ℝ := fun r =>
      if r = θ ∧ ¬ (r = 0 ∨ (r : ℝ≥0∞) < ruinTime X x D ω)
      then riskProcess X x D r ω else x + X.X r ω - rightLimit D r ω
    let E : ℝ≥0 → ℝ := fun r => Real.exp (-(q * (r : ℝ)))
    let μ := (dividendMeasure D ω).restrict (paymentTimes (ruinTime X x D ω) ∩ Iic (θ : ℝ))
    let z := x + X.X r ω - rightLimit D l ω
    (μ (Ioc (l : ℝ) (r : ℝ))).toReal * (E r * Q z (B r)) =
      if l < r then E r * (g z - g (B r)) else 0 := by 
  classical
  dsimp only
  by_cases hlt : l < r
  · rw [if_pos hlt, avram_locmoll_band_eligible_cell_mass X x D hD ω l r θ hlt hrθ hθ]
    have hr0 : r ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le hlt)
    by_cases he : (r : ℝ≥0∞) < ruinTime X x D ω
    · have hb : ¬ (r = θ ∧ ¬ (r = 0 ∨ (r : ℝ≥0∞) < ruinTime X x D ω)) :=
        fun h => h.2 (Or.inr he)
      simp only [if_pos he,if_neg hb]
      have h := avram_locmoll_band_secant_cell_mass g (x + X.X r ω - rightLimit D l ω)
        (x + X.X r ω - rightLimit D r ω)
      have hd : x + X.X r ω - rightLimit D l ω - (x + X.X r ω - rightLimit D r ω) =
          rightLimit D r ω - rightLimit D l ω := by ring
      dsimp only at h
      rw [hd] at h
      rw [mul_left_comm, mul_comm (rightLimit D r ω - rightLimit D l ω)]
      simp only [hd]
      exact congrArg (fun z : ℝ => Real.exp (-(q * (r : ℝ))) * z) h
    · have hr : r = θ := by
        apply le_antisymm hrθ
        by_contra! hn
        exact he ((show (r : ℝ≥0∞) < (θ : ℝ≥0∞) by exact_mod_cast hn).trans_le hθ)
      have hb : r = θ ∧ ¬ (r = 0 ∨ (r : ℝ≥0∞) < ruinTime X x D ω) :=
        ⟨hr,fun h => h.elim hr0 he⟩
      simp only [if_neg he,if_pos hb]
      have h := avram_locmoll_band_secant_cell_mass g (x + X.X r ω - rightLimit D l ω)
        (riskProcess X x D r ω)
      have hd : x + X.X r ω - rightLimit D l ω - riskProcess X x D r ω =
          D r ω - rightLimit D l ω := by unfold riskProcess; ring
      dsimp only at h
      rw [hd] at h
      rw [mul_left_comm, mul_comm (D r ω - rightLimit D l ω)]
      simp only [hd]
      exact congrArg (fun z : ℝ => Real.exp (-(q * (r : ℝ))) * z) h
  · have he : l = r := le_antisymm hlr (le_of_not_gt hlt)
    subst r
    simp
