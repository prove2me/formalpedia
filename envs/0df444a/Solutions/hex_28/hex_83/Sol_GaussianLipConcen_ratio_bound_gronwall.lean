-- Prove2me | solution 1 for GaussianLipConcen.ratio_bound_gronwall
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:53:09.080325+00:00
-- url     : https://prove2.me/submissions/bfd940b0-9245-4789-b9fc-6569f6c9c87f

import Definitions.hex_ab.hex_83.Def_SLT_GaussianLSI_TensorizedGLSI
import Definitions.hex_f8.hex_30.Def_SLT_LipschitzProperty
import Definitions.hex_12.hex_50.Def_SLT_MeasureInfrastructure
import Definitions.hex_49.hex_3f.Def_SLT_GaussianSobolevDense_LipschitzMollification
import Definitions.hex_88.hex_db.Def_SLT_GaussianLipConcen
import Theorems.hex_34.hex_1d.Thm_BernoulliLSI_jensenGap_self
import Theorems.hex_f9.hex_c2.Thm_GaussianPoincare_compactlySupportedSqMulLogToBCF_apply
import Theorems.hex_93.hex_bf.Thm_LogSobolev_gMinus_zero
import Theorems.hex_07.hex_13.Thm_LogSobolev_gPlus_zero
import Theorems.hex_a7.hex_bd.Thm_LogSobolev_logExtendedReal_zero
import Theorems.hex_4c.hex_34.Thm_LogSobolev_phi_zero
import Theorems.hex_5a.hex_34.Thm_LogSobolev_rothausDefect_zero
import Theorems.hex_87.hex_df.Thm_LogSobolev_sqrtTerm_zero
attribute [local simp] BernoulliLSI.jensenGap_self
attribute [local simp] GaussianPoincare.compactlySupportedSqMulLogToBCF_apply
attribute [local simp] LogSobolev.gMinus_zero
attribute [local simp] LogSobolev.gPlus_zero
attribute [local simp] LogSobolev.logExtendedReal_zero
attribute [local simp] LogSobolev.phi_zero
attribute [local simp] LogSobolev.rothausDefect_zero
attribute [local simp] LogSobolev.sqrtTerm_zero



set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real Finset BigOperators Function GaussianMeasure GaussianSobolev
open scoped ENNReal
open GaussianLipConcen
variable {n : ℕ}
namespace GaussianLipConcen
theorem _root_.solution (φ : ℝ → ℝ) (t : ℝ) (ht : 0 < t)
    (hφ_zero : φ 0 = 0)
    (hφ_deriv_zero : deriv φ 0 = 0)
    (hφ_diff : ∀ x, DifferentiableAt ℝ φ x)
    (h_diff_ineq : ∀ s, s ≠ 0 → s * deriv φ s - φ s ≤ 0) :
    φ t / t ≤ 0 := by
  by_contra h_contra
  push Not at h_contra
  -- If φ(t)/t > 0, we derive a contradiction
  have h_ratio_diff : ∀ x, x ∈ Set.Ioo (0 : ℝ) t → DifferentiableAt ℝ (fun s => φ s / s) x := by
    intro x hx
    apply DifferentiableAt.div (hφ_diff x) differentiableAt_id (ne_of_gt hx.1)
  have h_mvt : AntitoneOn (fun s => φ s / s) (Set.Ioo 0 t) :=
    antitoneOn_of_deriv_nonpos (convex_Ioo 0 t)
      (by
        apply ContinuousOn.div
        · apply continuousOn_of_forall_continuousAt
          intro x _
          exact (hφ_diff x).continuousAt
        · exact continuous_id.continuousOn
        · intro x hx; exact ne_of_gt hx.1)
      (by
        intro x hx
        rw [interior_Ioo] at hx
        apply (h_ratio_diff x hx).differentiableWithinAt)
      (by
        intro x hx
        simp only [interior_Ioo, Set.mem_Ioo] at hx
        have hx_pos : 0 < x := hx.1
        have hx_ne : x ≠ 0 := ne_of_gt hx_pos
        -- Compute derivative: d/dx(φ(x)/x) = (x*φ'(x) - φ(x))/x²
        have h_deriv_ratio : deriv (fun s => φ s / s) x =
            (x * deriv φ x - φ x) / x^2 := by
          have hf_eq : (fun s => φ s / s) = (fun s => φ s * s⁻¹) := by
            ext s; ring
          rw [hf_eq]
          have h1 : deriv (fun s => φ s * s⁻¹) x =
              deriv φ x * x⁻¹ + φ x * deriv (·⁻¹) x := by
            apply deriv_mul (hφ_diff x)
            exact differentiableAt_inv hx_ne
          rw [h1, deriv_inv]
          field_simp
          ring
        rw [h_deriv_ratio]
        have h3 := h_diff_ineq x hx_ne
        have hx_sq_pos : 0 < x^2 := sq_pos_of_pos hx_pos
        apply div_nonpos_of_nonpos_of_nonneg h3 (le_of_lt hx_sq_pos))
  -- Compute limit as s → 0+
  have h_limit : Filter.Tendsto (fun s => φ s / s) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have h_lhopital : Filter.Tendsto (fun s => φ s / s) (nhdsWithin 0 (Set.Ioi 0))
        (nhds (deriv φ 0)) := by
      have h_slope := (hφ_diff 0).hasDerivAt.tendsto_slope_zero_right
      simp only [zero_add, hφ_zero, sub_zero, smul_eq_mul, inv_mul_eq_div] at h_slope
      exact h_slope
    rw [hφ_deriv_zero] at h_lhopital
    exact h_lhopital
  -- The function φ(s)/s approaches 0 as s → 0+ and is decreasing for s > 0
  have h_mono : ∀ s, s ∈ Set.Ioo 0 t → φ s / s ≥ φ t / t := fun s hs => by
    have h_ratio_cont : ContinuousAt (fun x => φ x / x) t :=
      ContinuousAt.div (hφ_diff t).continuousAt continuousAt_id (ne_of_gt ht)
    have h_tendsto : Filter.Tendsto (fun y => φ y / y) (nhdsWithin t (Set.Iio t)) (nhds (φ t / t)) :=
      h_ratio_cont.tendsto.mono_left nhdsWithin_le_nhds
    haveI : (nhdsWithin t (Set.Iio t)).NeBot := inferInstance
    apply le_of_tendsto h_tendsto
    filter_upwards [Ioo_mem_nhdsLT hs.2] with y hy
    exact h_mvt hs ⟨lt_trans hs.1 hy.1, hy.2⟩ (le_of_lt hy.1)
  -- Derive contradiction
  have h_eps : φ t / t / 2 > 0 := by linarith
  obtain ⟨δ, hδ_pos, hδ_bound⟩ := Metric.tendsto_nhdsWithin_nhds.mp h_limit (φ t / t / 2) h_eps
  let s := min (t / 2) (δ / 2)
  have hs_pos : 0 < s := lt_min (by linarith) (by linarith)
  have hs_lt_t : s < t := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hs_lt_δ : s < δ := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have hs_in : s ∈ Set.Ioo 0 t := ⟨hs_pos, hs_lt_t⟩
  have h4 := h_mono s hs_in
  have hs_mem : s ∈ Set.Ioi 0 := hs_pos
  have hs_dist : dist s 0 < δ := by simp [abs_of_pos hs_pos, hs_lt_δ]
  have h5 := hδ_bound hs_mem hs_dist
  simp only [Real.dist_eq, sub_zero] at h5
  have h9 : |φ s / s| ≥ φ s / s := le_abs_self _
  linarith
end GaussianLipConcen
