-- Prove2me | solution 1 for UnitaryProducts.PaperProof.closedCellMultiplier_zero_limit
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:45:31.800352+00:00
-- url     : https://prove2.me/submissions/dfbe6d65-e541-485a-bc45-e0cac5d125bf

module
public import Definitions.hex_ae.hex_f5.Def_UnitaryProducts_PaperProof_ClosedCellCorrector
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Definitions.hex_b6.hex_92.Def_UnitaryProducts_PaperProof_ClosedCellLimit
public import Theorems.hex_8b.hex_00.Thm_UnitaryProducts_PaperProof_closedCellMultiplier_derivative
public import Theorems.hex_a7.hex_b6.Thm_UnitaryProducts_PaperProof_closedCellMultiplier_endpoints
public import Theorems.hex_41.hex_44.Thm_UnitaryProducts_Separation_analyticAt_frameMult_zero
public import Theorems.hex_c6.hex_97.Thm_UnitaryProducts_inverseLevelTime_last
public import Theorems.hex_b6.hex_33.Thm_UnitaryProducts_inverseLevelTime_zero
public import Theorems.hex_6f.hex_fd.Thm_UnitaryProducts_variationGauge_self
attribute [local simp] UnitaryProducts.inverseLevelTime_last
attribute [local simp] UnitaryProducts.inverseLevelTime_zero
attribute [local simp] UnitaryProducts.variationGauge_self



set_option autoImplicit true
@[expose] public section
public section
open Complex Real Set Filter MeasureTheory
open UnitaryProducts.Corrector
open scoped Topology
noncomputable section
open UnitaryProducts UnitaryProducts.PaperProof
namespace UnitaryProducts.PaperProof
theorem _root_.solution (τ : ℝ) (a : ℂ) :
    Tendsto (fun x : ℝ ↦ closedCellMultiplier τ x * a) (𝓝[≠] 0)
      (𝓝 (((τ : ℂ) ^ 2 / 2 - 1 / 24) * a)) := by
  let F : ℝ → ℂ := fun x ↦ Complex.exp (-(I * x * τ)) *
    (Complex.exp (I * x * (-1 / 2 : ℝ)) * (frameMult x : ℂ) +
      ∫ t in (-1 / 2 : ℝ)..τ, Complex.exp (I * x * t) * (t : ℂ))
  have heq (x : ℝ) (hx : |x| < 2 * π) : closedCellMultiplier τ x = F x := by
    have hd (t : ℝ) : HasDerivAt
        (fun u : ℝ ↦ Complex.exp (I * x * u) * closedCellMultiplier u x)
        (Complex.exp (I * x * t) * (t : ℂ)) t := by
      have ht : HasDerivAt (fun u : ℝ ↦ (u : ℂ)) 1 t := by
        simpa using (hasDerivAt_id' t).ofReal_comp
      have he := (ht.const_mul (I * x)).cexp
      refine (he.mul (closedCellMultiplier_derivative x t)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ ↦ rfl) |>.congr_deriv ?_
      ring
    have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (a := (-1 / 2 : ℝ)) (b := τ) (fun t _ ↦ hd t)
      ((show Continuous (fun t : ℝ ↦ Complex.exp (I * x * t) * (t : ℂ)) by
        fun_prop).intervalIntegrable _ _)
    rw [(closedCellMultiplier_endpoints hx).2] at hint
    have hinv : Complex.exp (-(I * x * τ)) * Complex.exp (I * x * τ) = 1 := by
      rw [← Complex.exp_add]
      simp
    dsimp only [F]
    rw [hint]
    calc
      closedCellMultiplier τ x =
          (Complex.exp (-(I * x * τ)) * Complex.exp (I * x * τ)) *
            closedCellMultiplier τ x := by rw [hinv, one_mul]
      _ = _ := by ring
  have hi : Continuous (fun x : ℝ ↦
      ∫ t in (-1 / 2 : ℝ)..τ, Complex.exp (I * x * t) * (t : ℂ)) := by
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (μ := volume) (by fun_prop) (-1 / 2) τ
  have hc : ContinuousAt F 0 := by
    have hframe : ContinuousAt (fun x : ℝ ↦ (frameMult x : ℂ)) 0 :=
      Complex.continuous_ofReal.continuousAt.comp
        UnitaryProducts.Separation.analyticAt_frameMult_zero.continuousAt
    exact (show ContinuousAt (fun x : ℝ ↦ Complex.exp (-(I * x * τ))) 0 by
      fun_prop).mul (((show ContinuousAt
        (fun x : ℝ ↦ Complex.exp (I * x * (-1 / 2 : ℝ))) 0 by
          fun_prop).mul hframe).add hi.continuousAt)
  have hnear : (fun x : ℝ ↦ closedCellMultiplier τ x) =ᶠ[𝓝 0] F := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (by positivity : 0 < 2 * π)] with x hx
    exact heq x (by simpa only [Metric.mem_ball, Real.dist_eq, sub_zero] using hx)
  have hzero : F 0 = (τ : ℂ) ^ 2 / 2 - 1 / 24 := by
    rw [← heq 0 (by simp [pi_pos]), closedCellMultiplier, if_pos rfl]
  have hlimit := (hc.tendsto.congr' hnear.symm).mul_const a
  simpa only [hzero] using hlimit.mono_left nhdsWithin_le_nhds
end UnitaryProducts.PaperProof
