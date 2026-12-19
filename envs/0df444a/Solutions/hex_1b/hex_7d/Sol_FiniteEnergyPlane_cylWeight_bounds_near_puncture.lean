-- Prove2me | solution 1 for FiniteEnergyPlane.cylWeight_bounds_near_puncture
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-12-18T19:48:04.890341+00:00
-- url     : https://prove2.me/submissions/4713a337-94aa-4a07-a8a3-ffed0b5c605d

import Definitions.hex_be.hex_c3.Def_FiniteEnergyPlane_GraphChart
import Mathlib.Analysis.InnerProductSpace.Calculus



/-! # W: the weight `cylWeight Γ₀` near a puncture. -/

namespace FiniteEnergyPlane

open Filter Topology Metric Set
open scoped ContDiff NNReal

noncomputable section

namespace KBCW

theorem w_aux (Γ₀ : Finset ℂ) (w₀ : ℂ) (hw₀ : w₀ ∈ Γ₀) :
    ∃ ε > 0, ∃ K > 0, ∀ z : ℂ, 0 < ‖z - w₀‖ → ‖z - w₀‖ < ε →
      z ∉ (Γ₀ : Set ℂ) ∧ K⁻¹ * ‖z - w₀‖ ≤ cylWeight Γ₀ z ∧ cylWeight Γ₀ z ≤ K * ‖z - w₀‖ ∧
        ‖fderiv ℝ (cylWeight Γ₀) z‖ ≤ K := by
  classical
  set f : ℂ → ℝ := fun z => ‖z - w₀‖ with hf
  set g : ℂ → ℝ := fun z => ∏ w ∈ Γ₀.erase w₀, ‖z - w‖ with hg
  have hfg : cylWeight Γ₀ = f * g := by
    funext z
    simp only [cylWeight, Pi.mul_apply, hf, hg]
    rw [← Finset.mul_prod_erase Γ₀ (fun w => ‖z - w‖) hw₀]
  have hne : ∀ w ∈ Γ₀.erase w₀, w₀ - w ≠ 0 := fun w hw =>
    sub_ne_zero.2 (Finset.ne_of_mem_erase hw).symm
  have hgC : ContDiffAt ℝ 1 g w₀ := by
    apply contDiffAt_prod
    intro w hw
    exact (contDiffAt_id.sub contDiffAt_const).norm ℝ (hne w hw)
  have hg0 : 0 < g w₀ := Finset.prod_pos fun w hw => norm_pos_iff.2 (hne w hw)
  have hE1 : ∀ᶠ z in 𝓝 w₀, g z ∈ Ioo (g w₀ / 2) (2 * g w₀) :=
    hgC.continuousAt.eventually (Ioo_mem_nhds (by linarith) (by linarith))
  have hE2 : ∀ᶠ z in 𝓝 w₀, ContDiffAt ℝ 1 g z := hgC.eventually (by simp)
  have hE3 : ∀ᶠ z in 𝓝 w₀, ‖fderiv ℝ g z‖ < ‖fderiv ℝ g w₀‖ + 1 :=
    (hgC.continuousAt_fderiv (by simp)).norm.eventually (gt_mem_nhds (by linarith))
  have hE4 : ∀ᶠ z in 𝓝 w₀, z ∉ ((Γ₀.erase w₀ : Finset ℂ) : Set ℂ) :=
    (Γ₀.erase w₀).finite_toSet.isClosed.isOpen_compl.mem_nhds (by simp)
  obtain ⟨ε, hε, hall⟩ := Metric.eventually_nhds_iff.1 (((hE1.and hE2).and hE3).and hE4)
  have hlip : LipschitzWith 1 f := LipschitzWith.of_dist_le_mul fun x y => by
    simp only [hf, Real.dist_eq, NNReal.coe_one, one_mul, dist_eq_norm]
    calc |‖x - w₀‖ - ‖y - w₀‖| ≤ ‖(x - w₀) - (y - w₀)‖ := abs_norm_sub_norm_le _ _
      _ = ‖x - y‖ := by congr 1; ring
  set K : ℝ := 2 / g w₀ + 2 * g w₀ + ε * (‖fderiv ℝ g w₀‖ + 1) + 1 with hK
  have hKpos : 0 < K := by positivity
  refine ⟨ε, hε, K, hKpos, fun z hz0 hzε => ?_⟩
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hall (by rwa [dist_eq_norm])
  have hzw : z ≠ w₀ := fun h => by simp [h] at hz0
  have hW : cylWeight Γ₀ z = f z * g z := by rw [hfg]; rfl
  refine ⟨fun hz => h4 ?_, ?_, ?_, ?_⟩
  · simp only [Finset.coe_erase, mem_diff, Finset.mem_coe, mem_singleton_iff]
    exact ⟨hz, hzw⟩
  · rw [hW]
    have hfz : f z = ‖z - w₀‖ := rfl
    rw [hfz]
    have hKi : K⁻¹ ≤ g w₀ / 2 := by
      rw [inv_le_comm₀ hKpos (by positivity)]
      have : 2 / g w₀ ≤ K := by
        have : 0 ≤ ε * (‖fderiv ℝ g w₀‖ + 1) := by positivity
        linarith [show 0 ≤ 2 * g w₀ by positivity]
      calc (g w₀ / 2)⁻¹ = 2 / g w₀ := by rw [inv_div]
        _ ≤ K := this
    calc K⁻¹ * ‖z - w₀‖ ≤ g w₀ / 2 * ‖z - w₀‖ := mul_le_mul_of_nonneg_right hKi (norm_nonneg _)
      _ ≤ ‖z - w₀‖ * g z := by rw [mul_comm]; exact mul_le_mul_of_nonneg_left h1.1.le (norm_nonneg _)
  · rw [hW]
    have hfz : f z = ‖z - w₀‖ := rfl
    rw [hfz, mul_comm]
    have : 2 * g w₀ ≤ K := by
      have : 0 ≤ ε * (‖fderiv ℝ g w₀‖ + 1) := by positivity
      linarith [show 0 ≤ 2 / g w₀ by positivity]
    exact mul_le_mul_of_nonneg_right (h1.2.le.trans this) (norm_nonneg _)
  · have hfd : DifferentiableAt ℝ f z :=
      (differentiableAt_id.sub_const w₀).norm ℝ (sub_ne_zero.2 hzw)
    have hgd : DifferentiableAt ℝ g z := h2.differentiableAt (by simp)
    rw [hfg, fderiv_mul hfd hgd]
    have hDf : ‖fderiv ℝ f z‖ ≤ 1 := by simpa using norm_fderiv_le_of_lipschitz ℝ hlip (x₀ := z)
    have hfz : ‖f z‖ ≤ ε := by
      simp only [hf, Real.norm_eq_abs, abs_norm]; exact hzε.le
    have hgz : ‖g z‖ ≤ 2 * g w₀ := by
      rw [Real.norm_eq_abs, abs_of_pos (by linarith [h1.1, hg0])]; exact h1.2.le
    calc ‖f z • fderiv ℝ g z + g z • fderiv ℝ f z‖
        ≤ ‖f z‖ * ‖fderiv ℝ g z‖ + ‖g z‖ * ‖fderiv ℝ f z‖ := by
          refine (norm_add_le _ _).trans ?_; rw [norm_smul, norm_smul]
      _ ≤ ε * (‖fderiv ℝ g w₀‖ + 1) + 2 * g w₀ * 1 := by
          gcongr
      _ ≤ K := by
          have : 0 ≤ 2 / g w₀ := by positivity
          linarith

end KBCW

end

end FiniteEnergyPlane

open FiniteEnergyPlane

open Metric

theorem solution (Γ₀ : Finset ℂ) (w₀ : ℂ) (hw₀ : w₀ ∈ Γ₀) :
    ∃ ε > 0, ∃ K > 0, ∀ z : ℂ, 0 < ‖z - w₀‖ → ‖z - w₀‖ < ε →
      z ∉ (Γ₀ : Set ℂ) ∧ K⁻¹ * ‖z - w₀‖ ≤ cylWeight Γ₀ z ∧ cylWeight Γ₀ z ≤ K * ‖z - w₀‖ ∧
        ‖fderiv ℝ (cylWeight Γ₀) z‖ ≤ K :=
  KBCW.w_aux Γ₀ w₀ hw₀
