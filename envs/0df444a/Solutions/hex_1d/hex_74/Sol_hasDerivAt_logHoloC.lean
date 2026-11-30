-- Prove2me | solution 1 for hasDerivAt_logHoloC
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:04:22.081273+00:00
-- url     : https://prove2.me/submissions/429460f0-ac00-4fbd-97b1-9607e5c46e3b

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Theorems.hex_31.hex_da.Thm_norm_mul_le_of_mem_ball
public import Theorems.hex_63.hex_0e.Thm_one_add_mem_slitPlane
public import Theorems.hex_9a.hex_75.Thm_one_sub_le_norm_one_add
public import Theorems.hex_ec.hex_89.Thm_norm_log_le

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology
variable {G : ℂ → ℝ} {a : ℂ → ℂ} {A r : ℝ} {c : ℂ}
theorem _root_.solution (hG : Integrable G) (ha : Measurable a) (hA : ∀ η, ‖a η‖ ≤ A)
    (hrA : r * A < 1) {w₀ : ℂ} (hw₀ : w₀ ∈ ball c r) :
    HasDerivAt (logHoloC G a c)
      (∫ η, (G η : ℂ) * ((1 + (w₀ - c) * a η)⁻¹ * a η)) w₀ := by
  have hA0 : 0 ≤ A := (norm_nonneg _).trans (hA 0)
  set m := 1 - r * A with hm
  have hmpos : 0 < m := by linarith
  have hz : ∀ x ∈ ball c r, ∀ η, m ≤ ‖1 + (x - c) * a η‖ ∧ ‖1 + (x - c) * a η‖ ≤ 2 ∧
      1 + (x - c) * a η ∈ Complex.slitPlane := by
    intro x hx η
    have h1 := norm_mul_le_of_mem_ball hA hx η
    have h2 : r * A ≤ 1 := hrA.le
    refine ⟨?_, ?_, one_add_mem_slitPlane (by linarith)⟩
    · exact le_trans (by linarith) one_sub_le_norm_one_add
    · calc ‖1 + (x - c) * a η‖ ≤ ‖(1 : ℂ)‖ + ‖(x - c) * a η‖ := norm_add_le _ _
        _ ≤ 2 := by rw [norm_one]; linarith
  have hmeas : ∀ x : ℂ, AEStronglyMeasurable (fun η => (G η : ℂ) *
      Complex.log (1 + (x - c) * a η)) := fun x =>
    (Complex.measurable_ofReal.comp_aemeasurable hG.aemeasurable).aestronglyMeasurable.mul
      ((Complex.measurable_log.comp (measurable_const.add
        (measurable_const.mul ha))).aestronglyMeasurable)
  have hint : Integrable (fun η => (G η : ℂ) * Complex.log (1 + (w₀ - c) * a η)) := by
    refine Integrable.mono' (hG.norm.mul_const (|Real.log m| + 1 + π)) (hmeas w₀)
      (Eventually.of_forall fun η => ?_)
    obtain ⟨h1, h2, _⟩ := hz w₀ hw₀ η
    rw [norm_mul, Complex.norm_real]
    exact mul_le_mul_of_nonneg_left (norm_log_le hmpos h1 h2) (norm_nonneg _)
  have := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (F := fun x η => (G η : ℂ) * Complex.log (1 + (x - c) * a η))
    (F' := fun x η => (G η : ℂ) * ((1 + (x - c) * a η)⁻¹ * a η))
    (bound := fun η => ‖G η‖ * (A / m)) (isOpen_ball.mem_nhds hw₀)
    (Eventually.of_forall hmeas) hint ?_ ?_ (hG.norm.mul_const _) ?_
  · exact this.2
  · exact (Complex.measurable_ofReal.comp_aemeasurable hG.aemeasurable).aestronglyMeasurable.mul
      (((measurable_const.add (measurable_const.mul ha)).inv.mul ha).aestronglyMeasurable)
  · refine Eventually.of_forall fun η x hx => ?_
    obtain ⟨h1, _, _⟩ := hz x hx η
    rw [norm_mul, Complex.norm_real, norm_mul, norm_inv]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    rw [inv_mul_eq_div]
    exact div_le_div₀ hA0 (hA η) hmpos h1
  · refine Eventually.of_forall fun η x hx => ?_
    obtain ⟨_, _, h3⟩ := hz x hx η
    have hlin : HasDerivAt (fun x : ℂ => 1 + (x - c) * a η) (a η) x := by
      simpa using ((hasDerivAt_id x).sub_const c).mul_const (a η) |>.const_add 1
    exact ((Complex.hasDerivAt_log h3).comp x hlin).const_mul (G η : ℂ)
