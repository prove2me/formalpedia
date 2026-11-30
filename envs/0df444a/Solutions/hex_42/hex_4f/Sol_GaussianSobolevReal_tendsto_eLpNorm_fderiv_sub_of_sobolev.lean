-- Prove2me | solution 1 for GaussianSobolevReal.tendsto_eLpNorm_fderiv_sub_of_sobolev
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:20:59.446313+00:00
-- url     : https://prove2.me/submissions/ab395077-63d4-4ed9-bbfd-a860e5f703cf

import Definitions.hex_ba.hex_ab.Def_SLT_GaussianSobolevDense_Density
import Definitions.hex_04.hex_f7.Def_SLT_GaussianLSI_Entropy
import Definitions.hex_19.hex_e5.Def_SLT_GaussianLSI_OneDimGLSICompSmo
import Definitions.hex_91.hex_39.Def_SLT_GaussianPoincare_TaylorBound
import Definitions.hex_83.hex_f2.Def_SLT_ConvergenceL1Subseq
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Definitions.hex_33.hex_bd.Def_SLT_GaussianLSI_OneDimGLSI
import Theorems.hex_34.hex_1d.Thm_BernoulliLSI_jensenGap_self
import Theorems.hex_f9.hex_c2.Thm_GaussianPoincare_compactlySupportedSqMulLogToBCF_apply
import Theorems.hex_93.hex_bf.Thm_LogSobolev_gMinus_zero
import Theorems.hex_07.hex_13.Thm_LogSobolev_gPlus_zero
import Theorems.hex_4c.hex_34.Thm_LogSobolev_phi_zero
import Theorems.hex_5a.hex_34.Thm_LogSobolev_rothausDefect_zero
import Theorems.hex_87.hex_df.Thm_LogSobolev_sqrtTerm_zero
attribute [local simp] BernoulliLSI.jensenGap_self
attribute [local simp] GaussianPoincare.compactlySupportedSqMulLogToBCF_apply
attribute [local simp] LogSobolev.gMinus_zero
attribute [local simp] LogSobolev.gPlus_zero
attribute [local simp] LogSobolev.phi_zero
attribute [local simp] LogSobolev.rothausDefect_zero
attribute [local simp] LogSobolev.sqrtTerm_zero



set_option autoImplicit false
open MeasureTheory Filter Topology ProbabilityTheory
open scoped ENNReal
open GaussianSobolevReal
open LogSobolev
noncomputable section
variable {μ : Measure ℝ}
namespace GaussianSobolevReal
theorem _root_.solution (f : ℝ → ℝ) (g : ℕ → ℝ → ℝ) (μ : Measure ℝ)
    (hf_diff : Differentiable ℝ f) (hg_diff : ∀ k, Differentiable ℝ (g k))
    (h_tend : Tendsto (fun k => GaussianSobolevNormSqReal (f - g k) μ) atTop (nhds 0)) :
    Tendsto (fun k => eLpNorm (fun x => ‖fderiv ℝ f x - fderiv ℝ (g k) x‖) 2 μ)
      atTop (nhds 0) := by
  have h_tend_sq :
      Tendsto (fun k => eLpNorm (fun x => ‖fderiv ℝ (f - g k) x‖) 2 μ ^ 2) atTop (nhds 0) := by
    have h_le : ∀ k,
        eLpNorm (fun x => ‖fderiv ℝ (f - g k) x‖) 2 μ ^ 2 ≤
          GaussianSobolevNormSqReal (f - g k) μ := by
      intro k
      simp [GaussianSobolevNormSqReal]
    have h_nonneg : ∀ k, (0 : ℝ≥0∞) ≤ eLpNorm (fun x => ‖fderiv ℝ (f - g k) x‖) 2 μ ^ 2 := by
      intro k
      exact bot_le
    refine
      tendsto_of_tendsto_of_tendsto_of_le_of_le
        (g := fun _ => (0 : ℝ≥0∞))
        (h := fun k => GaussianSobolevNormSqReal (f - g k) μ)
        (tendsto_const_nhds) h_tend h_nonneg h_le
  have h_tend_grad :
      Tendsto (fun k => eLpNorm (fun x => ‖fderiv ℝ (f - g k) x‖) 2 μ) atTop (nhds 0) := by
    rw [ENNReal.tendsto_nhds_zero] at h_tend_sq ⊢
    intro ε hε
    have hε' : 0 < ε ^ 2 := by
      have hε0 : ε ≠ 0 := ne_of_gt hε
      simpa [pow_two] using ENNReal.mul_pos hε0 hε0
    have h_eventually := h_tend_sq (ε ^ 2) hε'
    filter_upwards [h_eventually] with k hk
    exact (ENNReal.pow_le_pow_left_iff (n := 2) (by decide)).1 hk
  refine h_tend_grad.congr' ?_
  filter_upwards with k
  have h_eq :
      (fun x => ‖fderiv ℝ (f - g k) x‖) =
        fun x => ‖fderiv ℝ f x - fderiv ℝ (g k) x‖ := by
    funext x
    have h_sub : fderiv ℝ (f - g k) x = fderiv ℝ f x - fderiv ℝ (g k) x := by
      exact fderiv_sub (hf_diff x) (hg_diff k x)
    simp [h_sub]
  simp [h_eq]
end GaussianSobolevReal
