-- Prove2me | solution 2 for Auto.aux_leftBumpOneShort_integral_comp_inv_hasDeriv
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:36:11.773357+00:00
-- url     : https://prove2.me/submissions/c4239468-c069-48d4-87f9-ba20f46d2e5d

module
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_3f.hex_bb.Def_LeanNct_Auto_Reduction_AToLambda
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_d9.hex_6b.Def_LeanNct_Auto_Reduction_SmoothingDecomposition
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal
public import Definitions.hex_3b.hex_3f.Def_LeanNct_Auto_Reduction_FinalReduction

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
namespace Auto
theorem _root_.solution
    (H : ℝ → ℂ) (hH : ContDiff ℝ 2 H) (C : ℝ)
    (hHbound : ∀ y : ℝ, ‖deriv H y‖ ≤ C) (x : ℝ) :
    HasDerivAt
      (fun z : ℝ => ∫ t : ℝ in Icc (1 : ℝ) 2,
        H (t * z) * ((t⁻¹ : ℝ) : ℂ))
      (∫ t : ℝ in Icc (1 : ℝ) 2, deriv H (t * x)) x := by
  let μ : Measure ℝ := volume.restrict (Icc (1 : ℝ) 2)
  let F : ℝ → ℝ → ℂ := fun z t => H (t * z) * ((t⁻¹ : ℝ) : ℂ)
  let F' : ℝ → ℝ → ℂ := fun z t => deriv H (t * z)
  have hHcont : Continuous H := hH.continuous
  have hderiv_cont : Continuous (deriv H) := by
    rw [← iteratedDeriv_one]
    exact hH.continuous_iteratedDeriv 1 (by norm_num)
  have hHdiff : Differentiable ℝ H := hH.differentiable (by norm_num)
  have hFmeas : ∀ᶠ z in nhds x, AEStronglyMeasurable (F z) μ := by
    filter_upwards [] with z
    dsimp [F, μ]
    fun_prop
  have hFint : Integrable (F x) μ := by
    dsimp [F, μ]
    apply ContinuousOn.integrableOn_Icc
    apply (hHcont.comp_continuousOn (by fun_prop)).mul
    apply Complex.ofRealCLM.continuous.comp_continuousOn
    apply continuousOn_inv₀.mono
    intro t ht
    exact ne_of_gt (lt_of_lt_of_le zero_lt_one ht.1)
  have hFprimeMeas : AEStronglyMeasurable (F' x) μ := by
    dsimp [F', μ]
    fun_prop
  have hbound : ∀ᵐ t ∂μ, ∀ z ∈ Metric.ball x 1, ‖F' z t‖ ≤ C := by
    filter_upwards [] with t z hz
    dsimp [F']
    exact hHbound _
  have hCint : Integrable (fun _ : ℝ => C) μ := by
    dsimp [μ]
    exact integrableOn_const (isCompact_Icc.measure_lt_top.ne)
  have hdiff : ∀ᵐ t ∂μ, ∀ z ∈ Metric.ball x 1,
      HasDerivAt (fun w : ℝ => F w t) (F' z t) z := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht z hz
    dsimp [F, F']
    have hbase : HasDerivAt H (deriv H (t * z)) (t * z) :=
      (hHdiff (t * z)).hasDerivAt
    have htne : t ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one ht.1)
    have hchain := HasDerivAt.const_smul (t⁻¹ : ℝ)
      (HasDerivAt.scomp z hbase (hasDerivAt_const_mul t))
    have hcancel : (t⁻¹ : ℝ) • (t • deriv H (t * z)) = deriv H (t * z) := by
      rw [← mul_smul, inv_mul_cancel₀ htne, one_smul]
    rw [hcancel] at hchain
    have hfun : (t⁻¹ : ℝ) • (H ∘ fun w : ℝ => t * w) =
        fun w : ℝ => H (t * w) * ((t⁻¹ : ℝ) : ℂ) := by
      funext w
      change ((t⁻¹ : ℝ) : ℂ) * H (t * w) = _
      ring
    rw [hfun] at hchain
    exact hchain
  obtain ⟨_, hmain⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (bound := fun _ : ℝ => C) (F := F) (F' := F')
    (Metric.ball_mem_nhds x zero_lt_one) hFmeas hFint hFprimeMeas hbound hCint hdiff
  simpa [μ, F, F'] using hmain
end Auto
