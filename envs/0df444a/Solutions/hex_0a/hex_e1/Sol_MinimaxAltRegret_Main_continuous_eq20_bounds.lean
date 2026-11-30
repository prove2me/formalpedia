-- Prove2me | solution 1 for MinimaxAltRegret.Main.continuous_eq20_bounds
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T15:07:59.149514+00:00
-- url     : https://prove2.me/submissions/38ec73a6-abd7-4fbf-b97b-fb66a8021ca6

import Mathlib
import Definitions.hex_c3.hex_de.Def_MinimaxAltRegret_Main_Sampling
import Definitions.hex_ba.hex_eb.Def_MinimaxAltRegret_Main_LowerConstruction

noncomputable section

open MeasureTheory
open scoped BigOperators ENNReal

open MinimaxAltRegret.Main in
theorem solution (d T : ℕ) (hd : 0 < d) (hT : 0 < T) (B : ℝ)
    (h4 : B ≤ 4*(T : ℝ))
    (h20 : ∀ δ : ℝ, 0 < δ → δ < 1 → B ≤ 4*(T : ℝ)*δ + 10*(d : ℝ)*Real.log (1/δ)) :
    continuousUpperBounds d T B := by
  refine ⟨h4, ?_, h20⟩
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  have hT' : (0:ℝ) < T := by exact_mod_cast hT
  set δ : ℝ := d / (T + d) with hδ
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ < 1 := by rw [hδ, div_lt_one (by positivity)]; linarith
  have h := h20 δ hδ0 hδ1
  have hlog : 1/δ = 1 + (T:ℝ)/d := by
    rw [hδ]; field_simp; ring
  rw [hlog] at h
  have hy : 0 < 1 + (T:ℝ)/d := by positivity
  have key := Real.one_sub_inv_le_log_of_pos hy
  have e1 : 4*(T:ℝ)*δ = 4*(d:ℝ)*(1 - (1 + (T:ℝ)/d)⁻¹) := by
    rw [hδ]; field_simp; ring
  rw [e1] at h
  have : 4*(d:ℝ)*(1 - (1 + (T:ℝ)/d)⁻¹) ≤ 4*(d:ℝ)*Real.log (1 + (T:ℝ)/d) := by
    apply mul_le_mul_of_nonneg_left key; positivity
  nlinarith
