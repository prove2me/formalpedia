-- Prove2me | solution 1 for Mata2024.Bridges.boundedMeasurableConvolutionContinuous
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T20:14:37.621607+00:00
-- url     : https://prove2.me/submissions/811bc5ea-2d93-4a21-b5e1-c2eb9f65e519

import Mathlib
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology Convolution
noncomputable section
set_option autoImplicit false

theorem solution (f g : ℝ→ℝ) (hf : Integrable f) (hg : Integrable g)
    (C : ℝ) (hC : 0≤C) (hB : ∀ x, ‖g x‖≤C) :
    Continuous (fun x => ∫ y : ℝ,f y*g (x-y)) := by
  let F (u : ℝ→ℝ) (x : ℝ) := ∫ y : ℝ,u y*g (x-y)
  have IK (u : ℝ→ℝ) (hu : Integrable u) (x : ℝ) : Integrable (fun y => u y*g (x-y)) := by
    have H := hg.comp_sub_left x
    refine (hu.norm.const_mul C).mono' (hu.aestronglyMeasurable.mul H.aestronglyMeasurable) ?_
    exact Eventually.of_forall fun y => by
      rw [norm_mul,mul_comm]
      exact mul_le_mul_of_nonneg_right (hB _) (norm_nonneg _)
  have hErr (u : ℝ→ℝ) (hu : Integrable u) (x : ℝ) :
      dist (F f x) (F u x) ≤ C*∫ y : ℝ, ‖f y-u y‖ := by
    rw [Real.dist_eq]
    dsimp only [F]
    rw [← integral_sub (IK f hf x) (IK u hu x)]
    have H (y : ℝ) : f y*g (x-y)-u y*g (x-y)=(f y-u y)*g (x-y) := by ring
    simp_rw [H]
    rw [← integral_const_mul,← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans ?_
    apply integral_mono ((IK (fun y => f y-u y) (hf.sub hu) x).norm) ((hf.sub hu).norm.const_mul C)
    intro y
    change ‖(f y-u y)*g (x-y)‖ ≤ C*‖f y-u y‖
    rw [norm_mul,mul_comm]
    exact mul_le_mul_of_nonneg_right (hB _) (norm_nonneg _)
  apply continuous_iff_continuousAt.mpr
  intro x
  rw [Metric.continuousAt_iff]
  intro ε hε
  let η := ε/(4*(C+1))
  have hη : 0<η := by unfold η; positivity
  obtain ⟨u,hfu,hu⟩ := hf.exists_boundedContinuous_integral_sub_le hη
  have hc : Continuous (F u) := by
    have H : BddAbove (range fun x : ℝ => ‖u x‖) := ⟨‖u‖,by rintro _ ⟨x,rfl⟩; exact u.norm_coe_le_norm x⟩
    exact H.continuous_convolution_left_of_integrable (ContinuousLinearMap.mul ℝ ℝ) u.continuous hg
  have hBnd (y : ℝ) : dist (F f y) (F u y) ≤ C*η :=
    (hErr u hu y).trans (mul_le_mul_of_nonneg_left hfu hC)
  have hProd : C*η<ε/3 := by
    dsimp [η]
    have hpos : 0 < 4*(C+1) := by positivity
    rw [← mul_div_assoc,div_lt_iff₀ hpos]
    nlinarith
  obtain ⟨δ,hδ,hSub⟩ := (Metric.continuousAt_iff.mp hc.continuousAt) (ε/3) (by linarith)
  refine ⟨δ,hδ,fun y hy => ?_⟩
  have H := dist_triangle (F f y) (F u y) (F f x)
  have J := dist_triangle (F u y) (F u x) (F f x)
  have hh := hSub hy
  have hx := hBnd x
  rw [dist_comm (F f x) (F u x)] at hx
  linarith [hBnd y]
