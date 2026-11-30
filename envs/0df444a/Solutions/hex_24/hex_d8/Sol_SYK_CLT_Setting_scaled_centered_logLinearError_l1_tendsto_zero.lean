-- Prove2me | solution 1 for SYK.CLT.Setting.scaled_centered_logLinearError_l1_tendsto_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:16:49.601156+00:00
-- url     : https://prove2.me/submissions/e37d28ac-f3c9-4f6d-b748-9596db50eff8

module
public import Definitions.hex_5e.hex_01.Def_SYK_CLT_Log_Taylor
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Algebra.Order.Star.Real
public import Definitions.hex_69.hex_93.Def_SYK_CLT_Chaos_SecondChaosAsymptotic
public import Definitions.hex_45.hex_89.Def_SYK_CLT_Limit_EuclideanRelativeCLT
public import Definitions.hex_9f.hex_b9.Def_SYK_CLT_Limit_QuadraticGaussianVariance
public import Definitions.hex_9a.hex_75.Def_SYK_CLT_Log_EventBound
public import Definitions.hex_14.hex_82.Def_SYK_Probability_LpDistributionTransfer
public import Definitions.hex_d6.hex_c4.Def_SYK_CLT_Log_Asymptotics
public import Theorems.hex_4d.hex_2f.Thm_SYK_CLT_Setting_scaled_integral_logLinearError_tendsto_zero
public import Theorems.hex_ff.hex_9d.Thm_SYK_CLT_Setting_Y_zero
public import Theorems.hex_b5.hex_f6.Thm_SYK_CLT_Setting_logFluctuation_zero
public import Theorems.hex_44.hex_6d.Thm_SYK_CLT_Setting_logLinearError_integrable
public import Theorems.hex_c3.hex_0a.Thm_SYK_CLT_Setting_logLinearError_nonneg
public import Theorems.hex_22.hex_81.Thm_SYK_CLT_Setting_meanLogZ_zero
public import Theorems.hex_f0.hex_15.Thm_SYK_CLT_Setting_meanZ_zero
public import Theorems.hex_eb.hex_e8.Thm_SYK_CLT_Setting_relativeFluctuation_zero
public import Theorems.hex_a7.hex_cc.Thm_SYK_CLT_Setting_varianceZ_zero
public import Theorems.hex_29.hex_82.Thm_SYK_CLT_partitionFunction_zero
public import Theorems.hex_48.hex_50.Thm_SYK_CLT_realPartitionFunction_zero
public import Theorems.hex_4c.hex_29.Thm_SYK_CLT_realPartitionFunction_zero_coupling
public import Theorems.hex_16.hex_28.Thm_SYK_MatrixAnalysis_normalizedTraceCLM_apply
public import Theorems.hex_6d.hex_75.Thm_SYK_MatrixAnalysis_normalizedTrace_one
public import Theorems.hex_80.hex_c4.Thm_SYK_gibbsOperator_zero
public import Theorems.hex_cf.hex_27.Thm_SYK_length_orderedIndices
public import Theorems.hex_c4.hex_2e.Thm_SYK_normalizedHamiltonian_zero
public import Theorems.hex_71.hex_ee.Thm_SYK_normalizedTrace_one
public import Theorems.hex_63.hex_2c.Thm_SYK_partitionFunction_zero
public import Theorems.hex_5d.hex_7b.Thm_SYK_standardGaussianMeasure_eq_onEuclidean
attribute [local simp] SYK.CLT.Setting.Y_zero
attribute [local simp] SYK.CLT.Setting.logFluctuation_zero
attribute [local simp] SYK.CLT.Setting.meanLogZ_zero
attribute [local simp] SYK.CLT.Setting.meanZ_zero
attribute [local simp] SYK.CLT.Setting.relativeFluctuation_zero
attribute [local simp] SYK.CLT.Setting.varianceZ_zero
attribute [local simp] SYK.CLT.partitionFunction_zero
attribute [local simp] SYK.CLT.realPartitionFunction_zero
attribute [local simp] SYK.CLT.realPartitionFunction_zero_coupling
attribute [local simp] SYK.MatrixAnalysis.normalizedTraceCLM_apply
attribute [local simp] SYK.MatrixAnalysis.normalizedTrace_one
attribute [local simp] SYK.gibbsOperator_zero
attribute [local simp] SYK.length_orderedIndices
attribute [local simp] SYK.normalizedHamiltonian_zero
attribute [local simp] SYK.normalizedTrace_one
attribute [local simp] SYK.partitionFunction_zero
attribute [local simp] SYK.standardGaussianMeasure_eq_onEuclidean


section
public section
open MeasureTheory ProbabilityTheory Filter
open scoped Topology
open SYK.GaussianChaos SYK.Probability
namespace SYK.CLT
private theorem integral_norm_centered_le_two_integral
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (E : Ω → ℝ) (hE : Integrable E μ)
    (hEnonneg : ∀ ω, 0 ≤ E ω) :
    (∫ ω, ‖E ω - ∫ x, E x ∂μ‖ ∂μ) ≤ 2 * ∫ x, E x ∂μ := by
  have hmean : 0 ≤ ∫ x, E x ∂μ := integral_nonneg hEnonneg
  have hcent : Integrable (fun ω => E ω - ∫ x, E x ∂μ) μ :=
    hE.sub (integrable_const _)
  have hbound : ∀ ω, ‖E ω - ∫ x, E x ∂μ‖ ≤ E ω + ∫ x, E x ∂μ := by
    intro ω
    simpa only [Real.norm_eq_abs, abs_of_nonneg (hEnonneg ω),
      abs_of_nonneg hmean] using norm_sub_le (E ω) (∫ x, E x ∂μ)
  have h := integral_mono hcent.norm (hE.add (integrable_const _)) hbound
  simp only [Pi.add_apply] at h
  rw [integral_add hE (integrable_const _)] at h
  simpa [two_mul] using h
end SYK.CLT
end
end

set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory ProbabilityTheory Filter
open scoped Topology
open SYK.GaussianChaos SYK.Probability
open SYK SYK.CLT
namespace SYK.CLT
namespace Setting
theorem _root_.solution {q : ℕ}
    (S : Setting q) (hFE : AnnealedInput q S) :
    ∃ βq : ℝ, 0 < βq ∧ ∀ β : ℝ, |β| < βq →
      Tendsto (fun n => ∫ g,
        ‖S.fluctuationScale n *
          (S.logLinearError β n g -
            ∫ x, S.logLinearError β n x ∂standardGaussianMeasure (S.N n) q)‖
          ∂standardGaussianMeasure (S.N n) q) atTop (𝓝 0) := by
  obtain ⟨βq, hβq, hmean⟩ := S.scaled_integral_logLinearError_tendsto_zero hFE
  refine ⟨βq, hβq, ?_⟩
  intro β hβ
  have hupper := (hmean β hβ).const_mul 2
  refine squeeze_zero ?_ ?_ (by simpa using hupper)
  · intro n
    exact integral_nonneg fun g => norm_nonneg _
  · intro n
    let μ := standardGaussianMeasure (S.N n) q
    let E := S.logLinearError β n
    have hs : 0 ≤ S.fluctuationScale n := by
      unfold Setting.fluctuationScale
      positivity
    have hbound := integral_norm_centered_le_two_integral μ E
      (S.logLinearError_integrable β n) (S.logLinearError_nonneg β n)
    have hmul := mul_le_mul_of_nonneg_left hbound hs
    have heq : (∫ g, ‖S.fluctuationScale n *
        (E g - ∫ x, E x ∂μ)‖ ∂μ) =
        S.fluctuationScale n * (∫ g, ‖E g - ∫ x, E x ∂μ‖ ∂μ) := by
      simp only [norm_mul, Real.norm_eq_abs, abs_of_nonneg hs, integral_const_mul]
    rw [heq]
    simpa [μ, E, standardGaussianMeasure] using (show
      S.fluctuationScale n * (∫ g, ‖E g - ∫ x, E x ∂μ‖ ∂μ) ≤
        2 * (S.fluctuationScale n * ∫ x, E x ∂μ) from by
          calc
            _ ≤ S.fluctuationScale n * (2 * ∫ x, E x ∂μ) := hmul
            _ = _ := by ring)
end Setting
end SYK.CLT
