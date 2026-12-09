-- Prove2me | solution 1 for Noba2021.Bridges.lipschitzAdditiveTransition
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T15:30:35.50819+00:00
-- url     : https://prove2.me/submissions/d5d32b3f-c3d8-453a-a750-56ced89179c7

import Mathlib
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal
set_option autoImplicit false

theorem solution {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Z : Ω → ℝ) (hZ : Integrable Z P) (f : ℝ → ℝ) (K : ℝ≥0)
    (hf : LipschitzWith K f) :
    (∀ x, Integrable (fun ω => f (x+Z ω)) P) ∧
    LipschitzWith K (fun x => ∫ ω, f (x+Z ω) ∂P) := by
  have hb (x : ℝ) : |f x| ≤ |f 0|+(K:ℝ)*|x| := by
    have H := hf.dist_le_mul x 0
    rw [Real.dist_eq,Real.dist_eq,sub_zero] at H
    exact (by
      have hh := abs_add_le (f x-f 0) (f 0)
      rw [sub_add_cancel] at hh
      linarith)
  have hI (x : ℝ) : Integrable (fun ω => f (x+Z ω)) P := by
    have hm : AEMeasurable (fun ω => f (x+Z ω)) P :=
      hf.continuous.measurable.comp_aemeasurable (aemeasurable_const.add hZ.aemeasurable)
    refine ((integrable_const (|f 0|+(K:ℝ)*|x|)).add (hZ.abs.const_mul K)).mono'
      hm.aestronglyMeasurable ?_
    exact Eventually.of_forall (fun ω => by
      change ‖f (x+Z ω)‖ ≤ |f 0|+(K:ℝ)*|x|+(K:ℝ)*|Z ω|
      rw [Real.norm_eq_abs]
      calc
        _ ≤ |f 0|+(K:ℝ)*|x+Z ω| := hb _
        _ ≤ |f 0|+(K:ℝ)*(|x|+|Z ω|) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left (abs_add_le ..) K.coe_nonneg)
        _ = _ := by ring)
  refine ⟨hI, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
  rw [Real.dist_eq,← integral_sub (hI x) (hI y)]
  have H := norm_integral_le_of_norm_le_const (μ:=P)
    (f:=fun ω => f (x+Z ω)-f (y+Z ω)) (C:=(K:ℝ)*dist x y)
    (Eventually.of_forall fun ω => by
      have hh := hf.dist_le_mul (x+Z ω) (y+Z ω)
      simpa only [Real.norm_eq_abs, Real.dist_eq, add_sub_add_right_eq_sub] using hh)
  simpa only [Real.norm_eq_abs,probReal_univ,mul_one] using H
