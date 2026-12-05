-- Prove2me | solution 1 for FiniteEnergyPlane.exists_pos_bilin_apply_of_coercive_fderiv
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-12-04T23:45:49.051615+00:00
-- url     : https://prove2.me/submissions/2479ebb0-5852-4902-b070-d9409328f030

import Mathlib



namespace FiniteEnergyPlane

open Filter Topology

theorem exists_pos_bilin_apply_of_coercive_fderiv_aux {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (V : E → E) (x₀ : E) (hV : DifferentiableAt ℝ V x₀) (hV0 : V x₀ = 0)
    (β : E →L[ℝ] E →L[ℝ] ℝ) (κ : ℝ) (hκ : 0 < κ)
    (hβ : ∀ w, κ * ‖w‖ ^ 2 ≤ β w (fderiv ℝ V x₀ w)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x, 0 < ‖x - x₀‖ → ‖x - x₀‖ < δ → 0 < β (x - x₀) (V x) := by
  obtain ⟨c, hcdef⟩ : ∃ c : ℝ, c = κ / (2 * (‖β‖ + 1)) := ⟨_, rfl⟩
  have hβ0 : 0 ≤ ‖β‖ := norm_nonneg β
  have hc0 : 0 < c := by rw [hcdef]; positivity
  have hcβ : ‖β‖ * c ≤ κ / 2 := by
    have h1 : c * (2 * (‖β‖ + 1)) = κ := by rw [hcdef]; field_simp
    nlinarith
  have hlo := hV.hasFDerivAt.isLittleO.def hc0
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hlo
  refine ⟨δ, hδ, fun x hx0 hxδ => ?_⟩
  have hb := hball (show dist x x₀ < δ by rwa [dist_eq_norm])
  simp only [hV0, sub_zero] at hb
  have h1 := hβ (x - x₀)
  have hsplit : β (x - x₀) (V x) = β (x - x₀) (fderiv ℝ V x₀ (x - x₀)) +
      β (x - x₀) (V x - fderiv ℝ V x₀ (x - x₀)) := by
    rw [← map_add, add_sub_cancel]
  have h2 : |β (x - x₀) (V x - fderiv ℝ V x₀ (x - x₀))| ≤
      ‖β‖ * ‖x - x₀‖ * ‖V x - fderiv ℝ V x₀ (x - x₀)‖ := by
    have := β.le_opNorm₂ (x - x₀) (V x - fderiv ℝ V x₀ (x - x₀))
    rwa [Real.norm_eq_abs] at this
  have h3 : ‖β‖ * ‖x - x₀‖ * ‖V x - fderiv ℝ V x₀ (x - x₀)‖ ≤
      ‖β‖ * ‖x - x₀‖ * (c * ‖x - x₀‖) :=
    mul_le_mul_of_nonneg_left hb (by positivity)
  have h4 : ‖β‖ * ‖x - x₀‖ * (c * ‖x - x₀‖) ≤ κ / 2 * ‖x - x₀‖ ^ 2 := by
    have : ‖β‖ * ‖x - x₀‖ * (c * ‖x - x₀‖) = (‖β‖ * c) * ‖x - x₀‖ ^ 2 := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_right hcβ (by positivity)
  have h5 := (abs_le.1 (h2.trans (h3.trans h4))).1
  have h6 : 0 < κ / 2 * ‖x - x₀‖ ^ 2 := by positivity
  rw [hsplit]
  linarith

end FiniteEnergyPlane

open FiniteEnergyPlane

theorem solution {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (V : E → E) (x₀ : E) (hV : DifferentiableAt ℝ V x₀) (hV0 : V x₀ = 0)
    (β : E →L[ℝ] E →L[ℝ] ℝ) (κ : ℝ) (hκ : 0 < κ)
    (hβ : ∀ w, κ * ‖w‖ ^ 2 ≤ β w (fderiv ℝ V x₀ w)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x, 0 < ‖x - x₀‖ → ‖x - x₀‖ < δ → 0 < β (x - x₀) (V x) :=
  exists_pos_bilin_apply_of_coercive_fderiv_aux V x₀ hV hV0 β κ hκ hβ
