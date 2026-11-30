-- Prove2me | solution 1 for GaussianSobolevReal.tendsto_eLpNorm_sq_sub_of_tendsto_L2
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:21:08.658176+00:00
-- url     : https://prove2.me/submissions/c4388b8d-c1e6-44e9-b8a9-2f6d6af4b5ba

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
theorem _root_.solution
    (f : ℝ → ℝ) (g : ℕ → ℝ → ℝ) (μ : Measure ℝ)
    (hf_cont : Continuous f) (hg_cont : ∀ k, Continuous (g k))
    (hf_mem : MemLp f 2 μ)
    (h_tend : Tendsto (fun k => eLpNorm (f - g k) 2 μ) atTop (nhds 0)) :
    Tendsto (fun k => eLpNorm (fun x => (g k x)^2 - (f x)^2) (1 : ENNReal) μ) atTop (nhds 0) := by
  have h_holder : ∀ k,
      eLpNorm (fun x => (g k x)^2 - (f x)^2) (1 : ENNReal) μ ≤
        eLpNorm (fun x => g k x - f x) 2 μ * eLpNorm (fun x => g k x + f x) 2 μ := by
    intro k
    have h_meas1 : AEStronglyMeasurable (fun x => g k x - f x) μ :=
      (hg_cont k).aestronglyMeasurable.sub hf_cont.aestronglyMeasurable
    have h_meas2 : AEStronglyMeasurable (fun x => g k x + f x) μ :=
      (hg_cont k).aestronglyMeasurable.add hf_cont.aestronglyMeasurable
    have h_bound :
        ∀ᵐ x ∂μ,
          ‖(g k x - f x) * (g k x + f x)‖ ≤
            (1 : ℝ) * ‖g k x - f x‖ * ‖g k x + f x‖ := by
      refine Eventually.of_forall ?_
      intro x
      simp [norm_mul]
    have h_holder' := (eLpNorm_le_eLpNorm_mul_eLpNorm_of_nnnorm (p := 2) (q := 2) (r := 1)
        h_meas1 h_meas2 (fun a b => a * b) 1 h_bound)
    have h_eq : (fun x => (g k x)^2 - (f x)^2) =
        fun x => (g k x - f x) * (g k x + f x) := by
      ext x
      ring
    simpa [h_eq, mul_comm, mul_left_comm, mul_assoc] using h_holder'
  have h_tend' : Tendsto (fun k => eLpNorm (fun x => g k x - f x) 2 μ) atTop (nhds 0) := by
    refine h_tend.congr' ?_
    filter_upwards with k
    calc
      eLpNorm (f - g k) 2 μ
          = eLpNorm (fun x => f x - g k x) 2 μ := by
              rfl
      _ = eLpNorm (fun x => -(f x - g k x)) 2 μ := by
              symm
              exact eLpNorm_neg (fun x => f x - g k x) (2 : ENNReal) μ
      _ = eLpNorm (fun x => g k x - f x) 2 μ := by
              simp
  have h_eventually_small : ∀ᶠ k in atTop, eLpNorm (fun x => g k x - f x) 2 μ ≤ 1 := by
    have := (ENNReal.tendsto_nhds_zero.mp h_tend') 1 (by simp)
    filter_upwards [this] with k hk
    exact hk
  have h_bound_add : ∀ᶠ k in atTop,
      eLpNorm (fun x => g k x + f x) 2 μ ≤
        1 + 2 * eLpNorm f 2 μ := by
    filter_upwards [h_eventually_small] with k hk
    have h_meas1 : AEStronglyMeasurable (fun x => g k x - f x) μ :=
      (hg_cont k).aestronglyMeasurable.sub hf_cont.aestronglyMeasurable
    have h_meas2 : AEStronglyMeasurable (fun x => (2 : ℝ) * f x) μ :=
      hf_cont.aestronglyMeasurable.const_mul (2 : ℝ)
    have h_tri := eLpNorm_add_le h_meas1 h_meas2 (by norm_num : (1 : ℝ≥0∞) ≤ 2)
    have h_eq : (fun x => g k x + f x) = fun x => (g k x - f x) + (2 : ℝ) * f x := by
      funext x
      ring
    have h_scale : eLpNorm (fun x => (2 : ℝ) * f x) 2 μ = 2 * eLpNorm f 2 μ := by
      have h_scale' :
          eLpNorm ((2 : ℝ) • f) 2 μ = ‖(2 : ℝ)‖ₑ * eLpNorm f 2 μ := by
        simpa using
          (eLpNorm_const_smul (c := (2 : ℝ)) (f := f) (p := (2 : ℝ≥0∞)) (μ := μ))
      have h_norm : (‖(2 : ℝ)‖ₑ : ℝ≥0∞) = 2 := by
        rw [Real.enorm_eq_ofReal (by norm_num : (0 : ℝ) ≤ 2)]
        norm_num
      have h_eq : (fun x => (2 : ℝ) * f x) = (2 : ℝ) • f := by
        funext x
        simp
      simpa [h_eq, h_norm] using h_scale'
    have h_tri' : eLpNorm (fun x => g k x + f x) 2 μ ≤
        eLpNorm (fun x => g k x - f x) 2 μ + 2 * eLpNorm f 2 μ := by
      have h_tri'' :
          eLpNorm (fun x => (g k x - f x) + (2 : ℝ) * f x) 2 μ ≤
            eLpNorm (fun x => g k x - f x) 2 μ + eLpNorm (fun x => (2 : ℝ) * f x) 2 μ := by
        have h_add :
            ((fun x => g k x - f x) + fun x => (2 : ℝ) * f x) =
              fun x => (g k x - f x) + (2 : ℝ) * f x := by
          funext x
          rfl
        simpa [h_add] using h_tri
      simpa [h_eq, h_scale] using h_tri''
    have h_bound :
        eLpNorm (fun x => g k x - f x) 2 μ + 2 * eLpNorm f 2 μ ≤
          1 + 2 * eLpNorm f 2 μ := by
      simpa [add_comm, add_left_comm, add_assoc] using
        (add_le_add_right hk (2 * eLpNorm f 2 μ))
    exact le_trans h_tri' h_bound
  have h_mul_tend :
      Tendsto (fun k => (1 + 2 * eLpNorm f 2 μ) * eLpNorm (fun x => g k x - f x) 2 μ)
        atTop (nhds 0) := by
    have hf_ne : eLpNorm f 2 μ ≠ ∞ := by
      exact ne_of_lt hf_mem.eLpNorm_lt_top
    have h_const_ne : (1 + 2 * eLpNorm f 2 μ) ≠ ∞ := by
      apply ENNReal.add_ne_top.2
      constructor
      · simp
      · exact ENNReal.mul_ne_top (by simp) hf_ne
    have h_tend_mul :=
      ENNReal.Tendsto.const_mul h_tend' (Or.inr h_const_ne)
    simpa [mul_zero] using h_tend_mul
  refine
    (tendsto_of_tendsto_of_tendsto_of_le_of_le' (tendsto_const_nhds) h_mul_tend ?_ ?_)
  · filter_upwards with k
    exact (by simp)
  · filter_upwards [h_bound_add] with k hk
    have h_le := h_holder k
    have h_mul :
        eLpNorm (fun x => g k x - f x) 2 μ * eLpNorm (fun x => g k x + f x) 2 μ ≤
          eLpNorm (fun x => g k x - f x) 2 μ * (1 + 2 * eLpNorm f 2 μ) := by
      have h_mul' :=
        mul_le_mul_right hk (eLpNorm (fun x => g k x - f x) 2 μ)
      simpa [mul_comm] using h_mul'
    have h_mul' :
        eLpNorm (fun x => g k x - f x) 2 μ * eLpNorm (fun x => g k x + f x) 2 μ ≤
          (1 + 2 * eLpNorm f 2 μ) * eLpNorm (fun x => g k x - f x) 2 μ := by
      simpa [mul_comm] using h_mul
    exact le_trans h_le h_mul'
end GaussianSobolevReal
