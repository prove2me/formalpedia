-- Prove2me | solution 2 for Auto.aux_leftBumpOneShort_integral_comp_hasDeriv
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:36:18.620979+00:00
-- url     : https://prove2.me/submissions/1b6275ec-97ea-4aeb-a64a-ce929197b06b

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
    (H : ℝ → ℂ) (hH : ContDiff ℝ 1 H) (C : ℝ) (hC : 0 ≤ C)
    (hHbound : ∀ y : ℝ, ‖deriv H y‖ ≤ C) (x : ℝ) :
    HasDerivAt
      (fun z : ℝ => ∫ t : ℝ in Icc (1 : ℝ) 2, H (t * z))
      (∫ t : ℝ in Icc (1 : ℝ) 2, (t : ℝ) • deriv H (t * x)) x := by
  let μ : Measure ℝ := volume.restrict (Icc (1 : ℝ) 2)
  let F : ℝ → ℝ → ℂ := fun z t => H (t * z)
  let F' : ℝ → ℝ → ℂ := fun z t => (t : ℝ) • deriv H (t * z)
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
    exact (hHcont.comp_continuousOn (by fun_prop)).integrableOn_Icc
  have hFprimeMeas : AEStronglyMeasurable (F' x) μ := by
    dsimp [F', μ]
    fun_prop
  have hbound : ∀ᵐ t ∂μ, ∀ z ∈ Metric.ball x 1, ‖F' z t‖ ≤ 2 * C := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht z hz
    dsimp [F']
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (le_trans zero_lt_one.le ht.1)]
    calc
      t * ‖deriv H (t * z)‖ ≤ t * C :=
        mul_le_mul_of_nonneg_left (hHbound _) (le_trans zero_lt_one.le ht.1)
      _ ≤ 2 * C := mul_le_mul_of_nonneg_right ht.2 hC
  have hCint : Integrable (fun _ : ℝ => 2 * C) μ := by
    dsimp [μ]
    exact integrableOn_const (isCompact_Icc.measure_lt_top.ne)
  have hdiff : ∀ᵐ t ∂μ, ∀ z ∈ Metric.ball x 1,
      HasDerivAt (fun w : ℝ => F w t) (F' z t) z := by
    filter_upwards [] with t z hz
    dsimp [F, F']
    have hbase : HasDerivAt H (deriv H (t * z)) (t * z) :=
      (hHdiff (t * z)).hasDerivAt
    simpa [Function.comp_def] using
      (HasDerivAt.scomp z hbase (hasDerivAt_const_mul t))
  obtain ⟨_, hmain⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (bound := fun _ : ℝ => 2 * C) (F := F) (F' := F')
    (Metric.ball_mem_nhds x zero_lt_one) hFmeas hFint hFprimeMeas hbound hCint hdiff
  simpa [μ, F, F'] using hmain
end Auto
